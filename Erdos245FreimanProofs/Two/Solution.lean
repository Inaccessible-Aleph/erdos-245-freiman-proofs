/-
Copyright 2025 The Formal Conjectures Authors.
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

public import Mathlib.Data.EReal.Inv
public import Mathlib.Order.LiminfLimsup
public import Erdos245FreimanProofs.ZeroDensitySubseq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Solution: Erdős Problem 245, lower bound `2`

Sorry-free Lean 4 proof of `Erdos245.erdos_245.variants.two` via Mann's finite theorem (`+1` form,
proved via Dyson's `e`-transform) applied along record-minimum indices of the zero-density prefix
counting function.
-/

@[expose] public section

namespace Erdos245

open Filter Set Erdos245Freiman

open scoped Pointwise Topology

/--
For any `ε > 0`, the sumset ratio `|(A + A) ∩ [1, ⌊N⌋₊]| / |A ∩ [1, ⌊N⌋₊]|` exceeds `2 - ε`
for arbitrarily large real numbers `N`.

- **Intuition**: shift `A \ {0}` by its minimum `a₀ ≥ 1` to `B` with `0 ∈ B`. By
  `exists_sumset_ge_two_mul_sub_one`, there are arbitrarily large `n` with
  `|(B + B) ∩ [0, n]| ≥ 2 * |B ∩ [0, n]| - 1`. At `N = (n + 2 * a₀ : ℝ)`, the numerator is at
  least `2 * k - 1` and the denominator is at most `k + a₀` where `k = |B ∩ [0, n]| → ∞`, so
  `(2 * k - 1) / (k + a₀) ≥ 2 - ε` once `k` is large enough.
- **Necessity of hypotheses**:
  - `h_inf` ensures `k = |B ∩ [0, n]| → ∞` so the additive error `2 * a₀ + 1` becomes negligible.
  - `hf` (zero density) ensures `g(m) = (2 * |B ∩ [0, m]| - 1) / (m + 1) → 0` so arbitrarily large
    record minima exist; without it, `A = 2ℕ` has ratio `1 < 2`.
-/
lemma frequently_ge_two_sub_eps (A : Set ℕ) (h_inf : A.Infinite)
    (hf : atTop.Tendsto (fun N ↦ (A ∩ Icc 1 ⌊N⌋₊ |>.ncard : ℝ) / N) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ N : ℝ in atTop,
      ((2 - ε : ℝ) : EReal) ≤
        ((A + A) ∩ Icc 1 ⌊N⌋₊ |>.ncard : EReal) / (A ∩ Icc 1 ⌊N⌋₊).ncard := by
  rw [Filter.frequently_atTop]
  intro R
  rcases exists_shifted_zero_mem h_inf with ⟨a₀, B, ha₀, h0B, hcardB, hsumB, hupperB⟩
  have hdensB := shifted_tendsto_zero ha₀ hcardB hf
  rcases exists_nat_ge (((2 * a₀ + 1 : ℕ) : ℝ) / ε) with ⟨K₀, hK₀⟩
  let K : ℕ := max K₀ 1
  rcases exists_ncard_Icc_ge_of_infinite h_inf K with ⟨M₁, hM₁⟩
  rcases exists_nat_ge R with ⟨M₂, hM₂⟩
  rcases exists_sumset_ge_two_mul_sub_one h0B hdensB (max M₁ M₂) with ⟨n, hnM, hmann⟩
  have hnM₁ : M₁ ≤ n := le_trans (le_max_left M₁ M₂) hnM
  have hnM₂ : M₂ ≤ n := le_trans (le_max_right M₁ M₂) hnM
  let N : ℝ := ((n + 2 * a₀ : ℕ) : ℝ)
  have hRN : R ≤ N := by
    have h1 : (M₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnM₂
    have h2 : (n : ℝ) ≤ N := by
      dsimp [N]
      push_cast
      linarith
    linarith
  refine ⟨N, hRN, ?_⟩
  rw [show ⌊N⌋₊ = n + 2 * a₀ from Nat.floor_natCast (n + 2 * a₀)]
  let k : ℕ := (B ∩ Icc 0 n).ncard
  let num : ℕ := ((A + A) ∩ Icc 1 (n + 2 * a₀)).ncard
  let den : ℕ := (A ∩ Icc 1 (n + 2 * a₀)).ncard
  have hKk : K ≤ k := by
    dsimp [k]
    rw [hcardB n]
    exact hM₁ (n + a₀) (by omega)
  have hk1 : 1 ≤ k := le_trans (le_max_right K₀ 1) hKk
  have hK₀k : K₀ ≤ k := le_trans (le_max_left K₀ 1) hKk
  have hden_pos_nat : 1 ≤ den := le_trans (le_max_right K₀ 1) (hM₁ (n + 2 * a₀) (by omega))
  have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast (show 0 < den by omega)
  have hnum_ge : 2 * k - 1 ≤ num := le_trans hmann (hsumB n)
  have hden_le : den ≤ k + a₀ := hupperB n
  have hreal_ineq : 2 - ε ≤ (num : ℝ) / (den : ℝ) := by
    by_cases hε2 : 2 ≤ ε
    · have hnonneg : (0 : ℝ) ≤ (num : ℝ) / (den : ℝ) := by positivity
      linarith
    · have h2ε : 0 < 2 - ε := by linarith
      rw [le_div_iff₀ hden_pos]
      have hnum_real : 2 * (k : ℝ) - 1 ≤ (num : ℝ) := by
        have hcast : ((2 * k - 1 : ℕ) : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnum_ge
        rw [Nat.cast_sub (by omega), Nat.cast_mul] at hcast
        simpa using hcast
      have hden_real : (den : ℝ) ≤ (k : ℝ) + (a₀ : ℝ) := by exact_mod_cast hden_le
      have hεk : 2 * (a₀ : ℝ) + 1 ≤ ε * (k : ℝ) := by
        have h1 : ((2 * a₀ + 1 : ℕ) : ℝ) / ε ≤ (k : ℝ) :=
          hK₀.trans (by exact_mod_cast hK₀k)
        have h2 : ((2 * a₀ + 1 : ℕ) : ℝ) ≤ ε * (k : ℝ) := by
          have := (div_le_iff₀ hε).mp h1
          linarith
        push_cast at h2
        linarith
      have ha₀_nonneg : (0 : ℝ) ≤ (a₀ : ℝ) := by positivity
      nlinarith
  change ((2 - ε : ℝ) : EReal) ≤ (num : EReal) / (den : EReal)
  rw [← EReal.coe_natCast (n := num), ← EReal.coe_natCast (n := den), ← EReal.coe_div]
  exact EReal.coe_le_coe_iff.mpr hreal_ineq

/--
Let $A\subseteq\mathbb{N}$ be an infinite set such that $|A\cap \{1, ..., N\}| = o(N)$.
Then
$$
\limsup_{N\to\infty}\frac{|(A + A)\cap \{1, ..., N\}|}{|A \cap \{1, ..., N\}|} \geq 2.
$$
-/
theorem erdos_245.variants.two (A : Set ℕ) (h_inf : A.Infinite)
    (hf : atTop.Tendsto (fun N ↦ (A ∩ Icc 1 ⌊N⌋₊ |>.ncard : ℝ) / N) (𝓝 0)) :
    2 ≤ atTop.limsup
      fun N : ℝ ↦ ((A + A) ∩ Icc 1 ⌊N⌋₊ |>.ncard : EReal)
        / (A ∩ Icc 1 ⌊N⌋₊).ncard := by
  rw [← EReal.ge_of_forall_gt_iff_ge]
  intro z hz
  have hz2 : z < 2 := EReal.coe_lt_coe_iff.mp hz
  have hε : 0 < 2 - z := by linarith
  have hfreq := frequently_ge_two_sub_eps A h_inf hf hε
  have hle : ((2 - (2 - z) : ℝ) : EReal) ≤
      atTop.limsup fun N : ℝ ↦ ((A + A) ∩ Icc 1 ⌊N⌋₊ |>.ncard : EReal)
        / (A ∩ Icc 1 ⌊N⌋₊).ncard :=
    Filter.le_limsup_of_frequently_le hfreq
  simpa using hle

end Erdos245
