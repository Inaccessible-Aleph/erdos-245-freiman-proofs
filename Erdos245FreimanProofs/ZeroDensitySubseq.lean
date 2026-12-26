/-
Copyright 2026 Inaccessible-Aleph.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.Ring.Real
public import Erdos245FreimanProofs.MannFinite
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shift Reduction and Record-Minimum Subsequence for Zero-Density Sets

Given an infinite set `A : Set ℕ` with `|A ∩ [1, N]| / N → 0`, this module:
1. Removes `0` and shifts `A \ {0}` by its minimum element `a₀ ≥ 1` to obtain an infinite set
   `B : Set ℕ` with `0 ∈ B` and `|B ∩ [0, n]| / (n + 1) → 0`.
2. Exhibits arbitrarily large "record-minimum" indices `n` where the positive sequence
   `g(m) = (2 * |B ∩ [0, m]| - 1) / (m + 1)` attains a new prefix minimum: `∀ m ≤ n, g(n) ≤ g(m)`.
3. Combines Mann's finite theorem (`mann_finite_plus_one`) with these record-minimum indices to
   produce arbitrarily large `n` with `|(B + B) ∩ [0, n]| ≥ 2 * |B ∩ [0, n]| - 1`, and translates
   this bound back to `A`.
-/

@[expose] public section

open Filter Set
open scoped Pointwise Topology

namespace Erdos245Freiman

/--
Every positive real-valued sequence `g : ℕ → ℝ` converging to `0` has arbitrarily large
record-minimum indices `n ≥ M` satisfying `∀ m ≤ n, g n ≤ g m`.

- **Intuition**: let `μ = min_{m ≤ M} g m > 0`. Since `g k → 0`, the set `{k | g k < μ}` is
  nonempty; its minimum `n` strictly exceeds `M` and satisfies `g n < μ ≤ g m` for all `m < n`.
- **Necessity of hypotheses**:
  - Without `∀ m, 0 < g m`, `g 0 = 0` and `g (m + 1) = 1 / (m + 1)` has no record minimum above `0`.
  - Without `Tendsto g atTop (𝓝 0)`, `g m = 1 - 1 / (m + 2)` is strictly increasing and has no
    record minimum above `0`.
-/
lemma exists_record_min_of_pos_tendsto_zero {g : ℕ → ℝ} (hpos : ∀ m, 0 < g m)
    (htend : Tendsto g atTop (𝓝 0)) (M : ℕ) :
    ∃ n ≥ M, ∀ m ≤ n, g n ≤ g m := by
  classical
  let I : Finset ℕ := Finset.Icc 0 M
  have hI : I.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le M⟩⟩
  let μ : ℝ := I.inf' hI g
  have hμ_le : ∀ m ≤ M, μ ≤ g m := fun m hm ↦
    Finset.inf'_le g (Finset.mem_Icc.mpr ⟨Nat.zero_le m, hm⟩)
  have hμ_pos : 0 < μ := by
    rw [Finset.lt_inf'_iff]
    exact fun m _ ↦ hpos m
  rcases Metric.tendsto_atTop.mp htend μ hμ_pos with ⟨K, hK⟩
  have hEx : ∃ k : ℕ, g k < μ := by
    refine ⟨K, ?_⟩
    have hdist := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (hpos K)] at hdist
    exact hdist
  let n : ℕ := Nat.find hEx
  have hn_lt : g n < μ := Nat.find_spec hEx
  have hn_min : ∀ m < n, ¬ g m < μ := fun m hm ↦ Nat.find_min hEx hm
  have hMn : M ≤ n := by
    by_contra hlt
    have hnle : n ≤ M := le_of_lt (lt_of_not_ge hlt)
    linarith [hμ_le n hnle]
  refine ⟨n, hMn, fun m hm ↦ ?_⟩
  rcases eq_or_lt_of_le hm with rfl | hmlt
  · exact le_rfl
  · have hge : μ ≤ g m := le_of_not_gt (hn_min m hmlt)
    linarith

open Classical in
/--
For any set `B : Set ℕ` and `n : ℕ`, the finite prefix `B ∩ [0, n]` as a `Finset ℕ`.
-/
noncomputable def prefixFinset (B : Set ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 0 n).filter (· ∈ B)

/--
`countUpTo (prefixFinset B N) m` equals `(B ∩ Icc 0 m).ncard` for every `m ≤ N`.

- **Intuition**: filtering `B ∩ [0, N]` by `· ≤ m` yields `B ∩ [0, m]`, whose `Finset.card`
  matches `Set.ncard`.
- **Necessity of hypotheses**: if `m > N`, elements of `B ∩ (N, m]` are missed by
  `prefixFinset B N`.
-/
lemma countUpTo_prefixFinset_eq_ncard (B : Set ℕ) {m N : ℕ} (hmN : m ≤ N) :
    countUpTo (prefixFinset B N) m = (B ∩ Icc 0 m).ncard := by
  have hEq : (((prefixFinset B N).filter (· ≤ m) : Finset ℕ) : Set ℕ) = B ∩ Icc 0 m := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_filter, prefixFinset, Finset.mem_Icc,
      Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h0, _⟩, hxB⟩, hxm⟩
      exact ⟨hxB, h0, hxm⟩
    · rintro ⟨hxB, h0, hxm⟩
      exact ⟨⟨⟨h0, hxm.trans hmN⟩, hxB⟩, hxm⟩
  unfold countUpTo
  rw [← Set.ncard_coe_finset, hEq]

/--
`countUpTo (prefixFinset B N + prefixFinset B N) N` is at most `((B + B) ∩ Icc 0 N).ncard`.

- **Intuition**: every sum `x + y ≤ N` of elements `x, y ∈ B ∩ [0, N]` lies in `(B + B) ∩ [0, N]`.
- **Necessity of hypotheses**: the reverse inequality also holds since `x + y ≤ N` forces
  `x, y ≤ N` in `ℕ`, though only `≤` is needed for our lower bound on `((B + B) ∩ Icc 0 N).ncard`.
-/
lemma countUpTo_add_prefixFinset_le_ncard (B : Set ℕ) (N : ℕ) :
    countUpTo (prefixFinset B N + prefixFinset B N) N ≤ ((B + B) ∩ Icc 0 N).ncard := by
  unfold countUpTo
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ ((Set.finite_Icc 0 N).subset Set.inter_subset_right)
  intro x hx
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_add, prefixFinset,
    Finset.mem_Icc] at hx
  rcases hx with ⟨⟨a, ⟨_, haB⟩, b, ⟨_, hbB⟩, rfl⟩, hle⟩
  exact ⟨Set.add_mem_add haB hbB, Nat.zero_le _, hle⟩

/--
If `B : Set ℕ` contains `0` and has zero density (`|(B ∩ [0, n])| / (n + 1) → 0`), then for
every `M : ℕ` there exists `n ≥ M` such that
`2 * (B ∩ Icc 0 n).ncard - 1 ≤ ((B + B) ∩ Icc 0 n).ncard`.

- **Intuition**: apply `exists_record_min_of_pos_tendsto_zero` to
  `g(m) = (2 * |B ∩ [0, m]| - 1) / (m + 1) > 0` to obtain `n ≥ M` with `g(n) ≤ g(m)` for all
  `m ≤ n`, and invoke `mann_finite_plus_one` on `prefixFinset B n` with `γ = g(n)`.
- **Necessity of hypotheses**:
  - Without `0 ∈ B`, `g(m)` can be negative when `B ∩ [0, m] = ∅`, and Mann's theorem does not
    apply.
  - Without zero density, `B = {0, 100, 200, ...}` has `|(B + B) ∩ [0, n]| = |B ∩ [0, n]|` for
    all `n`.
-/
theorem exists_sumset_ge_two_mul_sub_one {B : Set ℕ} (h0 : 0 ∈ B)
    (hdens : Tendsto (fun n : ℕ ↦ ((B ∩ Icc 0 n).ncard : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
    (M : ℕ) :
    ∃ n ≥ M, 2 * (B ∩ Icc 0 n).ncard - 1 ≤ ((B + B) ∩ Icc 0 n).ncard := by
  classical
  have h0mem : ∀ k : ℕ, 0 ∈ prefixFinset B k := fun k ↦
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le k⟩, h0⟩
  have hcard_pos : ∀ m : ℕ, 1 ≤ (B ∩ Icc 0 m).ncard := fun m ↦ by
    rw [← countUpTo_prefixFinset_eq_ncard B le_rfl]
    exact one_le_countUpTo (h0mem m) m
  let g : ℕ → ℝ := fun m ↦ (2 * ((B ∩ Icc 0 m).ncard : ℝ) - 1) / ((m : ℝ) + 1)
  have hpos : ∀ m : ℕ, 0 < g m := fun m ↦ by
    have h1 : (1 : ℝ) ≤ ((B ∩ Icc 0 m).ncard : ℝ) := by exact_mod_cast hcard_pos m
    exact div_pos (by linarith) (by positivity)
  have htend : Tendsto g atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hdens ⊢
    intro ε hε
    rcases hdens (ε / 2) (by positivity) with ⟨N, hN⟩
    refine ⟨N, fun m hm ↦ ?_⟩
    have hdm := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdm
    have hgle : g m ≤ 2 * (((B ∩ Icc 0 m).ncard : ℝ) / ((m : ℝ) + 1)) := by
      dsimp [g]
      have hden : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hden.le
    rw [Real.dist_eq, sub_zero, abs_of_pos (hpos m)]
    linarith
  rcases exists_record_min_of_pos_tendsto_zero hpos htend M with ⟨n, hnM, hmin⟩
  have hmann := mann_finite_plus_one n (g n) (prefixFinset B n) (prefixFinset B n)
    (h0mem n) (h0mem n) (fun m hm ↦ by
      have hgm : g n ≤ g m := hmin m hm
      have hden : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hmul : g n * ((m : ℝ) + 1) ≤ 2 * ((B ∩ Icc 0 m).ncard : ℝ) - 1 :=
        (le_div_iff₀ hden).mp hgm
      rw [countUpTo_prefixFinset_eq_ncard B hm]
      linarith)
  have hreal : 2 * ((B ∩ Icc 0 n).ncard : ℝ) - 1 ≤ (((B + B) ∩ Icc 0 n).ncard : ℝ) := by
    calc
      2 * ((B ∩ Icc 0 n).ncard : ℝ) - 1
          = g n * ((n : ℝ) + 1) := by
            dsimp [g]
            rw [div_mul_cancel₀ _ (by positivity)]
      _ ≤ (countUpTo (prefixFinset B n + prefixFinset B n) n : ℝ) := hmann
      _ ≤ (((B + B) ∩ Icc 0 n).ncard : ℝ) := by
            exact_mod_cast countUpTo_add_prefixFinset_le_ncard B n
  have h1 : 1 ≤ (B ∩ Icc 0 n).ncard := hcard_pos n
  have hnat_cast : ((2 * (B ∩ Icc 0 n).ncard - 1 : ℕ) : ℝ) ≤
      (((B + B) ∩ Icc 0 n).ncard : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]
    simpa using hreal
  exact ⟨n, hnM, Nat.cast_le.mp hnat_cast⟩

/--
Counting function of an infinite set `A : Set ℕ` tends to infinity: for every `K : ℕ`,
there exists `M : ℕ` such that `K ≤ (A ∩ Icc 1 n).ncard` for all `n ≥ M`.

- **Intuition**: an infinite subset of `ℕ` contains a `K`-element finite subset `F ⊆ A \ {0}`;
  taking `M = F.sup id` ensures `F ⊆ A ∩ [1, n]` for all `n ≥ M`.
- **Necessity of hypotheses**: if `A` is finite, `(A ∩ Icc 1 n).ncard` is bounded by `A.ncard`.
-/
lemma exists_ncard_Icc_ge_of_infinite {A : Set ℕ} (h_inf : A.Infinite) (K : ℕ) :
    ∃ M : ℕ, ∀ n ≥ M, K ≤ (A ∩ Icc 1 n).ncard := by
  have hA1 : (A \ {0}).Infinite := h_inf.sdiff (Set.finite_singleton 0)
  rcases hA1.exists_subset_card_eq K with ⟨F, hFsub, hFcard⟩
  refine ⟨F.sup id, fun n hn ↦ ?_⟩
  rw [← hFcard, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ ((Set.finite_Icc 1 n).subset Set.inter_subset_right)
  intro x hx
  rcases hFsub hx with ⟨hxA, hx0⟩
  have hx1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr (by simpa using hx0)
  have hxle : x ≤ F.sup id := Finset.le_sup (f := id) (Finset.mem_coe.mp hx)
  exact ⟨hxA, hx1, hxle.trans hn⟩

/--
Shifting `A \ {0}` down by its minimum `a₀ ≥ 1` yields a set `B` with `0 ∈ B`,
`|B ∩ [0, n]| = |A ∩ [1, n + a₀]|`, `|(B + B) ∩ [0, n]| ≤ |(A + A) ∩ [1, n + 2 * a₀]|`,
and `|A ∩ [1, n + 2 * a₀]| ≤ |B ∩ [0, n]| + a₀`.

- **Intuition**: `x ↦ x + a₀` bijects `B ∩ [0, n]` onto
  `(A \ {0}) ∩ [a₀, n + a₀] = A ∩ [1, n + a₀]`; `y ↦ y + 2 * a₀` injects `(B + B) ∩ [0, n]` into
  `(A + A) ∩ [1, n + 2 * a₀]`; and `Icc 1 (n + 2 * a₀)` exceeds `Icc 1 (n + a₀)` by `a₀` integers.
- **Necessity of hypotheses**: `A.Infinite` ensures `A \ {0}` is nonempty so its minimum `a₀`
  belongs to `A` and is positive.
-/
lemma exists_shifted_zero_mem {A : Set ℕ} (h_inf : A.Infinite) :
    ∃ (a₀ : ℕ) (B : Set ℕ), 1 ≤ a₀ ∧ 0 ∈ B ∧
      (∀ n : ℕ, (B ∩ Icc 0 n).ncard = (A ∩ Icc 1 (n + a₀)).ncard) ∧
      (∀ n : ℕ, ((B + B) ∩ Icc 0 n).ncard ≤ ((A + A) ∩ Icc 1 (n + 2 * a₀)).ncard) ∧
      (∀ n : ℕ, (A ∩ Icc 1 (n + 2 * a₀)).ncard ≤ (B ∩ Icc 0 n).ncard + a₀) := by
  classical
  have hA1 : (A \ {0}).Infinite := h_inf.sdiff (Set.finite_singleton 0)
  have hEx : ∃ x : ℕ, x ∈ A \ {0} := hA1.nonempty
  let a₀ : ℕ := Nat.find hEx
  have ha₀_mem : a₀ ∈ A \ {0} := Nat.find_spec hEx
  have ha₀A : a₀ ∈ A := ha₀_mem.1
  have ha₀_pos : 1 ≤ a₀ := Nat.one_le_iff_ne_zero.mpr (by simpa using ha₀_mem.2)
  have ha₀_min : ∀ x ∈ A, 1 ≤ x → a₀ ≤ x := by
    intro x hxA hx1
    by_contra hlt
    exact Nat.find_min hEx (lt_of_not_ge hlt) ⟨hxA, by simp; omega⟩
  let B : Set ℕ := {x : ℕ | x + a₀ ∈ A}
  have h0B : 0 ∈ B := by simpa [B] using ha₀A
  have h1 : ∀ n : ℕ, (B ∩ Icc 0 n).ncard = (A ∩ Icc 1 (n + a₀)).ncard := by
    intro n
    have hImg : (· + a₀) '' (B ∩ Icc 0 n) = A ∩ Icc 1 (n + a₀) := by
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, B]
      constructor
      · rintro ⟨x, ⟨hxa, _, hxn⟩, rfl⟩
        exact ⟨hxa, by omega, by omega⟩
      · rintro ⟨hyA, hy1, hyle⟩
        have ha₀y : a₀ ≤ y := ha₀_min y hyA hy1
        refine ⟨y - a₀, ⟨?_, Nat.zero_le _, by omega⟩, by omega⟩
        simpa [Nat.sub_add_cancel ha₀y] using hyA
    rw [← Set.ncard_image_of_injective (B ∩ Icc 0 n) (add_left_injective a₀), hImg]
  refine ⟨a₀, B, ha₀_pos, h0B, h1, ?_, ?_⟩
  · intro n
    have hsub : (· + 2 * a₀) '' ((B + B) ∩ Icc 0 n) ⊆ (A + A) ∩ Icc 1 (n + 2 * a₀) := by
      rintro y ⟨z, ⟨hzBB, _, hzn⟩, rfl⟩
      rcases Set.mem_add.mp hzBB with ⟨x, hxB, w, hwB, rfl⟩
      dsimp only
      refine ⟨Set.mem_add.mpr ⟨x + a₀, hxB, w + a₀, hwB, by omega⟩, by omega, by omega⟩
    rw [← Set.ncard_image_of_injective ((B + B) ∩ Icc 0 n) (add_left_injective (2 * a₀))]
    exact Set.ncard_le_ncard hsub
      ((Set.finite_Icc 1 (n + 2 * a₀)).subset Set.inter_subset_right)
  · intro n
    have hsub : A ∩ Icc 1 (n + 2 * a₀) ⊆
        (A ∩ Icc 1 (n + a₀)) ∪ Icc (n + a₀ + 1) (n + 2 * a₀) := by
      intro x ⟨hxA, hx1, hx2⟩
      by_cases hle : x ≤ n + a₀
      · exact Or.inl ⟨hxA, hx1, hle⟩
      · exact Or.inr ⟨by omega, hx2⟩
    have hfin : ((A ∩ Icc 1 (n + a₀)) ∪ Icc (n + a₀ + 1) (n + 2 * a₀)).Finite :=
      ((Set.finite_Icc 1 (n + a₀)).subset Set.inter_subset_right).union
        (Set.finite_Icc (n + a₀ + 1) (n + 2 * a₀))
    have hle1 : (A ∩ Icc 1 (n + 2 * a₀)).ncard ≤
        (A ∩ Icc 1 (n + a₀)).ncard + (Icc (n + a₀ + 1) (n + 2 * a₀)).ncard :=
      (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_union_le _ _)
    have hIcc_card : (Icc (n + a₀ + 1) (n + 2 * a₀)).ncard = a₀ := by
      rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
      omega
    rw [← h1 n, hIcc_card] at hle1
    exact hle1

/--
Transfer of the real-indexed zero-density hypothesis `(A ∩ Icc 1 ⌊N⌋₊).ncard / N → 0` along
`N : ℝ` to the shifted natural-indexed density `(B ∩ Icc 0 n).ncard / (n + 1) → 0`.

- **Intuition**: evaluating the real limit at `N = (n + a₀ : ℝ)` gives
  `(A ∩ Icc 1 (n + a₀)).ncard / (n + a₀) → 0`, and for `n ≥ a₀` we have
  `(n + a₀) / (n + 1) ≤ 2`.
- **Necessity of hypotheses**: requires `1 ≤ a₀` so `n + a₀ > 0` for all `n : ℕ`.
-/
lemma shifted_tendsto_zero {A B : Set ℕ} {a₀ : ℕ} (ha₀ : 1 ≤ a₀)
    (hcard : ∀ n : ℕ, (B ∩ Icc 0 n).ncard = (A ∩ Icc 1 (n + a₀)).ncard)
    (hf : Tendsto (fun N : ℝ ↦ ((A ∩ Icc 1 ⌊N⌋₊).ncard : ℝ) / N) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((B ∩ Icc 0 n).ncard : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hf ⊢
  intro ε hε
  rcases hf (ε / 2) (by positivity) with ⟨R, hR⟩
  rcases exists_nat_ge R with ⟨M, hM⟩
  refine ⟨max a₀ M, fun n hn ↦ ?_⟩
  have hna₀ : a₀ ≤ n := le_trans (le_max_left a₀ M) hn
  have hnM : M ≤ n := le_trans (le_max_right a₀ M) hn
  let N : ℝ := ((n + a₀ : ℕ) : ℝ)
  have hRN : R ≤ N := by
    have h1 : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnM
    have h2 : (n : ℝ) ≤ N := by
      dsimp [N]
      push_cast
      linarith
    linarith
  have hdist := hR N hRN
  rw [Real.dist_eq, sub_zero, Nat.floor_natCast, ← hcard n] at hdist
  have hNpos : (0 : ℝ) < N := by
    dsimp [N]
    exact_mod_cast (show 0 < n + a₀ by omega)
  have hnonneg : (0 : ℝ) ≤ ((B ∩ Icc 0 n).ncard : ℝ) / N := by positivity
  rw [abs_of_nonneg hnonneg] at hdist
  have hlt1 : ((B ∩ Icc 0 n).ncard : ℝ) < (ε / 2) * N := (div_lt_iff₀ hNpos).mp hdist
  have hNle : N ≤ 2 * ((n : ℝ) + 1) := by
    have hle : (a₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hna₀
    dsimp [N]
    push_cast
    linarith
  have hlt2 : ((B ∩ Icc 0 n).ncard : ℝ) < ε * ((n : ℝ) + 1) := by nlinarith
  have hdiv : ((B ∩ Icc 0 n).ncard : ℝ) / ((n : ℝ) + 1) < ε :=
    (div_lt_iff₀ (by positivity)).mpr hlt2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hdiv

end Erdos245Freiman
