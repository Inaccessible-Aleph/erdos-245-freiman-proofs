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

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mann's Finite Sumset Density Theorem (`+1` Form) via Dyson's `e`-Transform

This module proves the exact finite `+1` form of Mann's theorem (Mann 1942; Dyson 1945) for finite
sets `A, B : Finset ℕ` containing `0`: if `γ : ℝ` satisfies
`(A ∩ [0, m]).card + (B ∩ [0, m]).card - 1 ≥ γ * (m + 1)` for all `m ≤ N`, then
`((A + B) ∩ [0, N]).card ≥ γ * (N + 1)`.

Unlike the classical Schnirelmann formulation on `[1, m]`, counting `0` on `[0, m]` eliminates any
need for `1 ∈ A` or `gcd(A) = 1`: `0 ∈ A` guarantees `countUpTo A m ≥ 1` for every `m`, while
preserving the exact induction via Dyson's `e`-transform with minimal active `e ∈ A`.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos245Freiman

/-- Number of elements of a finite set `S : Finset ℕ` in `{0, 1, ..., m}`. -/
def countUpTo (S : Finset ℕ) (m : ℕ) : ℕ :=
  (S.filter (· ≤ m)).card

/--
If `0 ∈ S`, then `countUpTo S m ≥ 1` for every `m : ℕ`.

- **Intuition**: `0 ≤ m` always holds, so `0 ∈ S.filter (· ≤ m)`.
- **Necessity of hypotheses**: without `0 ∈ S`, `S = {2}` has `countUpTo S 1 = 0`.
-/
lemma one_le_countUpTo {S : Finset ℕ} (h0 : 0 ∈ S) (m : ℕ) : 1 ≤ countUpTo S m :=
  Finset.one_le_card.mpr ⟨0, Finset.mem_filter.mpr ⟨h0, Nat.zero_le m⟩⟩

/--
`countUpTo S` is monotone in `m`.

- **Intuition**: enlarging the interval `[0, m]` to `[0, n]` only adds elements.
- **Necessity of hypotheses**: requires `m ≤ n`; otherwise `S = {1}`, `m = 1`, `n = 0` fails.
-/
lemma countUpTo_mono (S : Finset ℕ) {m n : ℕ} (hmn : m ≤ n) :
    countUpTo S m ≤ countUpTo S n :=
  Finset.card_le_card fun _ hx ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hmn⟩

/--
If `0 ∈ S` and `S` contains no elements in `[1, m]`, then `countUpTo S m = 1`.

- **Intuition**: the only element of `S` at most `m` is `0`.
- **Necessity of hypotheses**: if `S = {0, 1}` and `m = 1`, the hypothesis fails and
  `countUpTo S 1 = 2`.
-/
lemma countUpTo_eq_one_of_no_pos {S : Finset ℕ} (h0 : 0 ∈ S) {m : ℕ}
    (hno : ∀ x ∈ S, 1 ≤ x → m < x) : countUpTo S m = 1 := by
  have hEq : S.filter (· ≤ m) = {0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hxS, hxm⟩
      rcases Nat.eq_zero_or_pos x with rfl | hxpos
      · rfl
      · exact absurd (hno x hxS hxpos) (not_lt.mpr hxm)
    · rintro rfl
      exact ⟨h0, Nat.zero_le m⟩
  simp [countUpTo, hEq]

/--
Additive-step splitting lower bound: if every `x ∈ A` with `x ≤ m - step` satisfies `x + step ∈ A`
(with `1 ≤ step ≤ m`), then `countUpTo A (step - 1) + countUpTo A (m - step) ≤ countUpTo A m`.

- **Intuition**: `A ∩ [0, step - 1]` and `(A ∩ [0, m - step]) + step` are disjoint subsets of
  `A ∩ [0, m]`, because the first lies strictly below `step` and the second lies at or above `step`.
- **Necessity of hypotheses**: without `1 ≤ step`, `step - 1 = 0` overlaps with `0 + step = 0`.
-/
lemma countUpTo_add_split {A : Finset ℕ} {step m : ℕ} (hstep : 1 ≤ step) (hm : step ≤ m)
    (hshift : ∀ x ∈ A, x ≤ m - step → x + step ∈ A) :
    countUpTo A (step - 1) + countUpTo A (m - step) ≤ countUpTo A m := by
  let L : Finset ℕ := A.filter (· ≤ step - 1)
  let R : Finset ℕ := (A.filter (· ≤ m - step)).image (· + step)
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro y hyL hyR
    have hy1 : y ≤ step - 1 := (Finset.mem_filter.mp hyL).2
    rcases Finset.mem_image.mp hyR with ⟨x, _, rfl⟩
    omega
  have hsub : L ∪ R ⊆ A.filter (· ≤ m) := by
    intro y hy
    rcases Finset.mem_union.mp hy with hyL | hyR
    · rcases Finset.mem_filter.mp hyL with ⟨hyA, hyl⟩
      exact Finset.mem_filter.mpr ⟨hyA, by omega⟩
    · rcases Finset.mem_image.mp hyR with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxA, hxm⟩
      exact Finset.mem_filter.mpr ⟨hshift x hxA hxm, by omega⟩
  have hRcard : R.card = countUpTo A (m - step) :=
    Finset.card_image_of_injective _ (add_left_injective step)
  have hcard : L.card + R.card ≤ (A.filter (· ≤ m)).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  simpa [countUpTo, L, hRcard] using hcard

/--
Additive-step density propagation: if `A` has density at least `γ` on every initial segment
`[0, r]` with `r < step`, and `A` is closed under `+ step` inside `[0, m]`, then `A` has
density at least `γ` on `[0, m]`.

- **Intuition**: for `m ≥ step`, partition `A ∩ [0, m]` into `A ∩ [0, step - 1]` and
  `A ∩ [step, m]`; the map `x ↦ x + step` embeds `A ∩ [0, m - step]` into the second piece,
  allowing strong induction on `m`.
- **Necessity of hypotheses**:
  - Without `1 ≤ step`, strong induction on `m` does not terminate (`m - 0 = m`).
  - Without `+ step`-closure on `[0, m]`, `A = {0, 1}`, `step = 2`, `m = 3`, `γ = 1` has
    `countUpTo A 0 = 1`, `countUpTo A 1 = 2`, yet `countUpTo A 3 = 2 < 4`.
-/
lemma countUpTo_ge_of_add_closed {A : Finset ℕ} {step : ℕ} {γ : ℝ} (hstep : 1 ≤ step)
    (hbase : ∀ r < step, γ * (r + 1 : ℝ) ≤ (countUpTo A r : ℝ)) :
    ∀ m : ℕ, (∀ x ∈ A, x + step ≤ m → x + step ∈ A) →
      γ * (m + 1 : ℝ) ≤ (countUpTo A m : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hclosed
    by_cases hm : m < step
    · exact hbase m hm
    · have hm : step ≤ m := le_of_not_gt hm
      have hsplit := countUpTo_add_split hstep hm fun x hx hxm ↦ hclosed x hx (by omega)
      have h1 : γ * ((step - 1 : ℕ) + 1 : ℝ) ≤ (countUpTo A (step - 1) : ℝ) :=
        hbase (step - 1) (by omega)
      have h2 : γ * ((m - step : ℕ) + 1 : ℝ) ≤ (countUpTo A (m - step) : ℝ) :=
        ih (m - step) (by omega) fun x hx hxs ↦ hclosed x hx (by omega)
      have hs1 : ((step - 1 : ℕ) : ℝ) + 1 = (step : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hstep
      have hs2 : ((m - step : ℕ) : ℝ) + (step : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hm
      have hmul : γ * ((m : ℝ) + 1) =
          γ * (((step - 1 : ℕ) : ℝ) + 1) + γ * (((m - step : ℕ) : ℝ) + 1) := by
        rw [hs1, ← hs2]
        ring
      have hcast : (countUpTo A (step - 1) : ℝ) + (countUpTo A (m - step) : ℝ) ≤
          (countUpTo A m : ℝ) := by
        exact_mod_cast hsplit
      linarith

/--
Dyson's `e`-transform preserves sumset containment inside `[0, N]`: setting
`A' = A ∪ {e + b | b ∈ B, e + b ≤ N}` and `B' = {b ∈ B | e + b ∈ A}`, we have
`(A' + B') ∩ [0, N] ⊆ (A + B) ∩ [0, N]`.

- **Intuition**: elements of `A' + B'` are either `a + b'` (already in `A + B`) or
  `(e + b) + b' = (e + b') + b`, which lies in `A + B` because `b' ∈ B'` implies `e + b' ∈ A`.
- **Necessity of hypotheses**: the condition `e + b' ∈ A` in the definition of `B'` is essential;
  otherwise `(e + b) + b'` need not lie in `A + B`.
-/
lemma dysonTransform_sumset_subset (A B : Finset ℕ) (e N : ℕ) :
    let A' := A ∪ (B.filter (fun b ↦ e + b ≤ N)).image (e + ·)
    let B' := B.filter (fun b ↦ e + b ∈ A)
    (A' + B').filter (· ≤ N) ⊆ (A + B).filter (· ≤ N) := by
  intro A' B' x hx
  simp only [Finset.mem_filter, Finset.mem_add] at hx ⊢
  rcases hx with ⟨⟨a, ha, b', hb', rfl⟩, hle⟩
  rcases Finset.mem_filter.mp hb' with ⟨hb'B, heb'A⟩
  rcases Finset.mem_union.mp ha with haA | haImg
  · exact ⟨⟨a, haA, b', hb'B, rfl⟩, hle⟩
  · rcases Finset.mem_image.mp haImg with ⟨b, hbFilt, rfl⟩
    have hbB : b ∈ B := (Finset.mem_filter.mp hbFilt).1
    refine ⟨⟨e + b', heb'A, b, hbB, ?_⟩, hle⟩
    ring

/--
Dyson's exact counting identity: for every `m` with `e ≤ m ≤ N`,
`countUpTo A' m + countUpTo B' (m - e) = countUpTo A m + countUpTo B (m - e)`.

- **Intuition**: the new elements added to `A ∩ [0, m]` are precisely
  `{e + b | b ∈ B \ B', b ≤ m - e}`, which are in bijection via `b ↦ e + b` with the elements
  removed from `B ∩ [0, m - e]`.
- **Necessity of hypotheses**:
  - `e ≤ m` is needed so that `m - e` is the exact natural subtraction cutoff.
  - `m ≤ N` is needed because `A'` truncates `e + B` at `N`; for `m > N`, elements with
    `N < e + b ≤ m` are removed from `B'` without being added to `A'`.
-/
lemma dysonTransform_countUpTo_add (A B : Finset ℕ) (e N m : ℕ) (hem : e ≤ m) (hmN : m ≤ N) :
    let A' := A ∪ (B.filter (fun b ↦ e + b ≤ N)).image (e + ·)
    let B' := B.filter (fun b ↦ e + b ∈ A)
    countUpTo A' m + countUpTo B' (m - e) = countUpTo A m + countUpTo B (m - e) := by
  intro A' B'
  let D : Finset ℕ := (B.filter (· ≤ m - e)).filter (fun b ↦ e + b ∉ A)
  have hA'eq : A'.filter (· ≤ m) = A.filter (· ≤ m) ∪ D.image (e + ·) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, A', D]
    constructor
    · rintro ⟨hxA | ⟨b, ⟨hbB, _⟩, rfl⟩, hxm⟩
      · exact Or.inl ⟨hxA, hxm⟩
      · by_cases hebA : e + b ∈ A
        · exact Or.inl ⟨hebA, hxm⟩
        · exact Or.inr ⟨b, ⟨⟨hbB, by omega⟩, hebA⟩, rfl⟩
    · rintro (⟨hxA, hxm⟩ | ⟨b, ⟨⟨hbB, hbm⟩, _⟩, rfl⟩)
      · exact ⟨Or.inl hxA, hxm⟩
      · exact ⟨Or.inr ⟨b, ⟨hbB, by omega⟩, rfl⟩, by omega⟩
  have hdisj : Disjoint (A.filter (· ≤ m)) (D.image (e + ·)) := by
    rw [Finset.disjoint_left]
    intro x hxA hxD
    rcases Finset.mem_image.mp hxD with ⟨b, hbD, rfl⟩
    exact (Finset.mem_filter.mp hbD).2 (Finset.mem_filter.mp hxA).1
  have hA'card : countUpTo A' m = countUpTo A m + D.card := by
    unfold countUpTo
    rw [hA'eq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (add_right_injective e)]
  have hB'eq : B'.filter (· ≤ m - e) = (B.filter (· ≤ m - e)).filter (fun b ↦ e + b ∈ A) := by
    ext b
    simp only [Finset.mem_filter, B']
    tauto
  have hBcard : countUpTo B' (m - e) + D.card = countUpTo B (m - e) := by
    unfold countUpTo
    rw [hB'eq, ← Finset.card_union_of_disjoint]
    · congr 1
      ext b
      simp only [Finset.mem_union, Finset.mem_filter, D]
      tauto
    · rw [Finset.disjoint_left]
      intro b hb1 hb2
      exact (Finset.mem_filter.mp hb2).2 (Finset.mem_filter.mp hb1).2
  omega

/--
**Mann's Finite Theorem (`+1` form)**: Let `A, B : Finset ℕ` contain `0`, let `N : ℕ`, and let
`γ : ℝ`. If for every `m ≤ N`,
`γ * (m + 1) ≤ countUpTo A m + countUpTo B m - 1`,
then `γ * (N + 1) ≤ countUpTo (A + B) N`.

- **Intuition**: by strong induction on `|(B ∩ [1, N])|`. If `countUpTo A N ≥ γ * (N + 1)`, we
  are done since `A ⊆ A + B`. Otherwise `B ∩ [1, N]` is nonempty (with minimum `b₁ ≥ 1`) and
  `A` cannot be closed under `+ b₁` on `[0, N]` (by `countUpTo_ge_of_add_closed`). Taking the
  *minimal* `e ∈ A` with `∃ b ∈ B, e + b ≤ N ∧ e + b ∉ A`, Dyson's `e`-transform strictly shrinks
  `|(B ∩ [1, N])|` while preserving the density hypothesis for all `m ≤ N` (using `+ b₁`-closure
  on `[0, e - 1]` for `m < e`, and splitting on the first `b* ∈ B ∩ (m - e, m]` for `m ≥ e`).
- **Necessity of hypotheses**:
  - Without `0 ∈ A` and `0 ∈ B`, `A = {1}`, `B = {1}`, `N = 1`, `γ = 1/2` fails because
    `countUpTo A 0 = 0`, and shifting `A, B` breaks `A ⊆ A + B`.
  - Without the `- 1` term in the hypothesis, `A = B = {0, 2}`, `N = 3`, `γ = 3/4` satisfies
    `countUpTo A m + countUpTo B m ≥ 3/4 * (m + 1)` for all `m ≤ 3` except `m = 1` (where
    `2 ≥ 1.5`), yet `countUpTo (A + B) 3 = 2 < 3`.
-/
theorem mann_finite_plus_one (N : ℕ) (γ : ℝ) :
    ∀ (A B : Finset ℕ), 0 ∈ A → 0 ∈ B →
      (∀ m ≤ N, γ * (m + 1 : ℝ) ≤ (countUpTo A m : ℝ) + (countUpTo B m : ℝ) - 1) →
      γ * (N + 1 : ℝ) ≤ (countUpTo (A + B) N : ℝ) := by
  suffices hmain : ∀ k : ℕ, ∀ (A B : Finset ℕ),
      (B.filter (fun b ↦ 1 ≤ b ∧ b ≤ N)).card = k →
      0 ∈ A → 0 ∈ B →
      (∀ m ≤ N, γ * (m + 1 : ℝ) ≤ (countUpTo A m : ℝ) + (countUpTo B m : ℝ) - 1) →
      γ * (N + 1 : ℝ) ≤ (countUpTo (A + B) N : ℝ) by
    intro A B hA0 hB0 h
    exact hmain _ A B rfl hA0 hB0 h
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro A B hk hA0 hB0 h
    by_cases hA_done : γ * (N + 1 : ℝ) ≤ (countUpTo A N : ℝ)
    · have hsub : A.filter (· ≤ N) ⊆ (A + B).filter (· ≤ N) := by
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨haA, haN⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_add.mpr ⟨a, haA, 0, hB0, add_zero a⟩, haN⟩
      have hcard : (countUpTo A N : ℝ) ≤ (countUpTo (A + B) N : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact hA_done.trans hcard
    · have hA_done : (countUpTo A N : ℝ) < γ * (N + 1 : ℝ) := lt_of_not_ge hA_done
      let Bpos : Finset ℕ := B.filter (fun b ↦ 1 ≤ b ∧ b ≤ N)
      have hBpos_nonempty : Bpos.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hB1 : countUpTo B N = 1 :=
          countUpTo_eq_one_of_no_pos hB0 fun b hb hb1 ↦ by
            by_contra hle
            have hle : b ≤ N := le_of_not_gt hle
            have : b ∈ Bpos := Finset.mem_filter.mpr ⟨hb, hb1, hle⟩
            simp [hempty] at this
        have hN := h N le_rfl
        rw [hB1] at hN
        norm_num at hN
        linarith
      let b₁ : ℕ := Bpos.min' hBpos_nonempty
      have hb₁_mem : b₁ ∈ Bpos := Finset.min'_mem Bpos hBpos_nonempty
      have hb₁B : b₁ ∈ B := (Finset.mem_filter.mp hb₁_mem).1
      have hb₁_ge : 1 ≤ b₁ := (Finset.mem_filter.mp hb₁_mem).2.1
      have hb₁_le : b₁ ≤ N := (Finset.mem_filter.mp hb₁_mem).2.2
      have hbase_b₁ : ∀ r < b₁, γ * (r + 1 : ℝ) ≤ (countUpTo A r : ℝ) := by
        intro r hr
        have hBr : countUpTo B r = 1 :=
          countUpTo_eq_one_of_no_pos hB0 fun b hb hb1 ↦ by
            by_contra hle
            have hle : b ≤ r := le_of_not_gt hle
            have hbpos : b ∈ Bpos := Finset.mem_filter.mpr ⟨hb, hb1, by omega⟩
            have hmin : b₁ ≤ b := Finset.min'_le Bpos b hbpos
            omega
        have hr_ineq := h r (by omega)
        rw [hBr] at hr_ineq
        norm_num at hr_ineq
        linarith
      let S : Finset ℕ := A.filter (fun a ↦ a ≤ N ∧ ∃ b ∈ B, a + b ≤ N ∧ a + b ∉ A)
      have hS_nonempty : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hclosed : ∀ x ∈ A, x + b₁ ≤ N → x + b₁ ∈ A := by
          intro x hxA hxb
          by_contra hnotA
          have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hxA, by omega, b₁, hb₁B, hxb, hnotA⟩
          simp [hempty] at hxS
        have hAN := countUpTo_ge_of_add_closed hb₁_ge hbase_b₁ N hclosed
        linarith
      let e : ℕ := S.min' hS_nonempty
      have heS : e ∈ S := Finset.min'_mem S hS_nonempty
      have heA : e ∈ A := (Finset.mem_filter.mp heS).1
      have heN : e ≤ N := (Finset.mem_filter.mp heS).2.1
      rcases (Finset.mem_filter.mp heS).2.2 with ⟨b₀, hb₀B, heb₀N, heb₀_notA⟩
      let A' : Finset ℕ := A ∪ (B.filter (fun b ↦ e + b ≤ N)).image (e + ·)
      let B' : Finset ℕ := B.filter (fun b ↦ e + b ∈ A)
      have hA'0 : 0 ∈ A' := Finset.mem_union_left _ hA0
      have hB'0 : 0 ∈ B' := Finset.mem_filter.mpr ⟨hB0, by simpa using heA⟩
      have hB'lt : (B'.filter (fun b ↦ 1 ≤ b ∧ b ≤ N)).card < k := by
        rw [← hk]
        refine Finset.card_lt_card ⟨?_, ?_⟩
        · intro b hb
          rcases Finset.mem_filter.mp hb with ⟨hbB', hrange⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hbB').1, hrange⟩
        · intro hsub
          have hb₀_pos : 1 ≤ b₀ := by
            by_contra h0
            have hb₀0 : b₀ = 0 := by omega
            subst hb₀0
            exact heb₀_notA (by simpa using heA)
          have hb₀_in : b₀ ∈ B.filter (fun b ↦ 1 ≤ b ∧ b ≤ N) :=
            Finset.mem_filter.mpr ⟨hb₀B, hb₀_pos, by omega⟩
          have hb₀_in' := hsub hb₀_in
          exact heb₀_notA (Finset.mem_filter.mp (Finset.mem_filter.mp hb₀_in').1).2
      have h' : ∀ m ≤ N, γ * (m + 1 : ℝ) ≤ (countUpTo A' m : ℝ) + (countUpTo B' m : ℝ) - 1 := by
        intro m hmN
        rcases Nat.eq_zero_or_pos e with he0 | hepos
        · have hid : countUpTo A' m + countUpTo B' (m - e) =
              countUpTo A m + countUpTo B (m - e) :=
            dysonTransform_countUpTo_add A B e N m (by omega) hmN
          have hid0 : countUpTo A' m + countUpTo B' m = countUpTo A m + countUpTo B m := by
            simpa [he0] using hid
          have hcast : (countUpTo A' m : ℝ) + (countUpTo B' m : ℝ) =
              (countUpTo A m : ℝ) + (countUpTo B m : ℝ) := by
            exact_mod_cast hid0
          linarith [h m hmN]
        · have hmin_e : ∀ a ∈ A, a < e → ∀ b ∈ B, a + b ≤ N → a + b ∈ A := by
            intro a haA hae b hbB habN
            by_contra hnotA
            have haS : a ∈ S := Finset.mem_filter.mpr ⟨haA, by omega, b, hbB, habN, hnotA⟩
            have hle : e ≤ a := Finset.min'_le S a haS
            omega
          have hlt_e : ∀ r < e, γ * (r + 1 : ℝ) ≤ (countUpTo A r : ℝ) := fun r hr ↦
            countUpTo_ge_of_add_closed hb₁_ge hbase_b₁ r fun x hxA hxb ↦
              hmin_e x hxA (by omega) b₁ hb₁B (by omega)
          by_cases hme : m < e
          · have hAsub : countUpTo A m ≤ countUpTo A' m :=
              Finset.card_le_card fun x hx ↦
                Finset.mem_filter.mpr
                  ⟨Finset.mem_union_left _ (Finset.mem_filter.mp hx).1,
                    (Finset.mem_filter.mp hx).2⟩
            have hB'1 : 1 ≤ countUpTo B' m := one_le_countUpTo hB'0 m
            have h1 : (countUpTo A m : ℝ) ≤ (countUpTo A' m : ℝ) := by exact_mod_cast hAsub
            have h2 : (1 : ℝ) ≤ (countUpTo B' m : ℝ) := by exact_mod_cast hB'1
            linarith [hlt_e m hme]
          · have hme : e ≤ m := le_of_not_gt hme
            have hid : countUpTo A' m + countUpTo B' (m - e) =
                countUpTo A m + countUpTo B (m - e) :=
              dysonTransform_countUpTo_add A B e N m hme hmN
            have hB'mono : countUpTo B' (m - e) ≤ countUpTo B' m :=
              countUpTo_mono B' (Nat.sub_le m e)
            have hstep_real : (countUpTo A m : ℝ) + (countUpTo B (m - e) : ℝ) ≤
                (countUpTo A' m : ℝ) + (countUpTo B' m : ℝ) := by
              have hnat : countUpTo A m + countUpTo B (m - e) ≤
                  countUpTo A' m + countUpTo B' m := by omega
              exact_mod_cast hnat
            let T : Finset ℕ := B.filter (fun b ↦ m - e < b ∧ b ≤ m)
            by_cases hT : T.Nonempty
            · let bStar : ℕ := T.min' hT
              have hbStar_mem : bStar ∈ T := Finset.min'_mem T hT
              have hbStarB : bStar ∈ B := (Finset.mem_filter.mp hbStar_mem).1
              have hbStar_gt : m - e < bStar := (Finset.mem_filter.mp hbStar_mem).2.1
              have hbStar_le : bStar ≤ m := (Finset.mem_filter.mp hbStar_mem).2.2
              have hB_eq : countUpTo B (m - e) = countUpTo B (bStar - 1) := by
                unfold countUpTo
                congr 1
                ext b
                simp only [Finset.mem_filter]
                constructor
                · rintro ⟨hbB, hble⟩
                  exact ⟨hbB, by omega⟩
                · rintro ⟨hbB, hble⟩
                  refine ⟨hbB, ?_⟩
                  by_contra hgt
                  have hgt : m - e < b := lt_of_not_ge hgt
                  have hbT : b ∈ T := Finset.mem_filter.mpr ⟨hbB, hgt, by omega⟩
                  have hmin : bStar ≤ b := Finset.min'_le T b hbT
                  omega
              have hAsplit : countUpTo A (bStar - 1) + countUpTo A (m - bStar) ≤
                  countUpTo A m :=
                countUpTo_add_split (by omega) hbStar_le fun x hxA hxm ↦
                  hmin_e x hxA (by omega) bStar hbStarB (by omega)
              have h1 := h (bStar - 1) (by omega)
              have h2 := hlt_e (m - bStar) (by omega)
              have hs1 : ((bStar - 1 : ℕ) : ℝ) + 1 = (bStar : ℝ) := by
                exact_mod_cast Nat.sub_add_cancel (show 1 ≤ bStar by omega)
              have hs2 : ((m - bStar : ℕ) : ℝ) + (bStar : ℝ) = (m : ℝ) := by
                exact_mod_cast Nat.sub_add_cancel hbStar_le
              have hmul : γ * ((m : ℝ) + 1) =
                  γ * (((bStar - 1 : ℕ) : ℝ) + 1) + γ * (((m - bStar : ℕ) : ℝ) + 1) := by
                rw [hs1, ← hs2]
                ring
              have hAcast : (countUpTo A (bStar - 1) : ℝ) + (countUpTo A (m - bStar) : ℝ) ≤
                  (countUpTo A m : ℝ) := by exact_mod_cast hAsplit
              rw [hB_eq] at hstep_real
              linarith
            · rw [Finset.not_nonempty_iff_eq_empty] at hT
              have hB_eq : countUpTo B (m - e) = countUpTo B m := by
                unfold countUpTo
                congr 1
                ext b
                simp only [Finset.mem_filter]
                constructor
                · rintro ⟨hbB, hble⟩
                  exact ⟨hbB, by omega⟩
                · rintro ⟨hbB, hble⟩
                  refine ⟨hbB, ?_⟩
                  by_contra hgt
                  have hgt : m - e < b := lt_of_not_ge hgt
                  have hbT : b ∈ T := Finset.mem_filter.mpr ⟨hbB, hgt, hble⟩
                  simp [hT] at hbT
              rw [hB_eq] at hstep_real
              linarith [h m hmN]
      have hIH := ih _ hB'lt A' B' rfl hA'0 hB'0 h'
      have hsum_sub : countUpTo (A' + B') N ≤ countUpTo (A + B) N :=
        Finset.card_le_card (dysonTransform_sumset_subset A B e N)
      have hsum_cast : (countUpTo (A' + B') N : ℝ) ≤ (countUpTo (A + B) N : ℝ) := by
        exact_mod_cast hsum_sub
      exact hIH.trans hsum_cast

end Erdos245Freiman
