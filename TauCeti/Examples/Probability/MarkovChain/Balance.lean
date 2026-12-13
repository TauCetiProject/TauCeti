/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Balance

/-!
# Examples: balance of jump rates

Worked cases of `TauCeti.Probability.IsBalanced` and `TauCeti.Probability.reverseRate`.

* The cycle `0 → 1 → 2 → 0` with unit rates: the uniform weights are balanced, the reversed rates
  run the cycle the other way, and detailed balance fails.
* The converse of Kelly's lemma, `isBalanced_iff_outRate_reverseRate_eq_outRate`, needs nonzero
  weights: on two states with the single rate `q 0 1 = 1`, the weights `(0, 1)` are balanced while
  the reversed rates leave `0` at total rate `0 ≠ 1`.
* It also needs finite weights: with `q 0 1 = q 1 0 = 1`, the weights `(⊤, ⊤)` are balanced
  while the reversed rates `⊤ * 1 / ⊤ = 0` leave each state at total rate `0 ≠ 1`.
* `isBalanced_truncate_iff` needs finite outflows on `A`: on three states with `q 0 1 = 1`,
  `q 1 0 = 0` and all rates to and from `2` equal to `⊤`, the unit weights are balanced and the
  partial balance equations hold on `A = {0, 1}` (both sides are `⊤`), while for the truncated
  rates no flow enters `0` and one unit leaves it.
* The single-server queue on `ℕ` with arrival rate `1` and service rate `2`: the geometric
  weights `2⁻ⁿ` are in detailed balance, so they are balanced, and their restriction to
  `{0, …, K}` is balanced for the rates truncated there (the queue that holds at most `K`
  customers, including the one in service).

## References

* F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley, 1979, Theorems 1.12 and 1.13,
  pp. 28–31.
-/

public section

open TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Examples.RateBalance

/-! ### The three-state cycle -/

/-- The rates of the cycle `0 → 1 → 2 → 0`, each jump at rate `1`. -/
noncomputable def cycleRate (i j : Fin 3) : ℝ≥0∞ :=
  if j = i + 1 then 1 else 0

/-- The uniform weights are balanced for the cycle: one unit of flow enters and leaves every
state. -/
theorem isBalanced_cycleRate : IsBalanced cycleRate 1 := by
  rw [isBalanced_iff]
  intro j
  fin_cases j <;> simp [outRate_def, tsum_fintype, Fin.sum_univ_three, cycleRate]

/-- For the uniform weights, the reversed rates of the cycle run it the other way. -/
theorem reverseRate_cycleRate (j k : Fin 3) : reverseRate cycleRate 1 j k = cycleRate k j := by
  simp [reverseRate_apply]

/-- The cycle is not in detailed balance for the uniform weights: one unit of flow goes from `0`
to `1`, none from `1` to `0`. -/
theorem not_detailedBalance_cycleRate :
    ¬ ∀ j k : Fin 3, j ≠ k →
      (1 : Fin 3 → ℝ≥0∞) j * cycleRate j k = (1 : Fin 3 → ℝ≥0∞) k * cycleRate k j := by
  intro h
  simpa [cycleRate] using h 0 1 (by decide)

/-! ### The converse of Kelly's lemma needs nonzero, finite weights -/

/-- The single rate `q 0 1 = 1` on two states. -/
noncomputable def oneWayRate (i j : Fin 2) : ℝ≥0∞ :=
  if i = 0 ∧ j = 1 then 1 else 0

/-- The weights `(0, 1)` are balanced for the single rate `0 → 1`: no flow enters or leaves `0`
with weight, and none enters or leaves `1`. -/
theorem isBalanced_oneWayRate : IsBalanced oneWayRate ![0, 1] := by
  rw [isBalanced_iff]
  intro j
  fin_cases j <;> simp [outRate_def, tsum_fintype, oneWayRate]

/-- For the weights `(0, 1)`, the reversed rates of the single rate `0 → 1` leave `0` at total
rate `0`, while the original rates leave it at rate `1`. -/
theorem outRate_reverseRate_oneWayRate :
    outRate (reverseRate oneWayRate ![0, 1]) 0 = 0 ∧ outRate oneWayRate 0 = 1 := by
  simp [outRate_def, tsum_fintype, reverseRate_apply, oneWayRate]

/-- The rates `q 0 1 = q 1 0 = 1` on two states. -/
noncomputable def swapRate (_ _ : Fin 2) : ℝ≥0∞ := 1

/-- Infinite weights are balanced for the rates `q 0 1 = q 1 0 = 1`, while the reversed rates
`⊤ * 1 / ⊤ = 0` leave each state at total rate `0` and the original rates at rate `1`. -/
theorem isBalanced_swapRate_top :
    IsBalanced swapRate (fun _ ↦ ⊤) ∧
      outRate (reverseRate swapRate fun _ ↦ ⊤) 0 = 0 ∧ outRate swapRate 0 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isBalanced_iff]
    intro j
    fin_cases j <;> simp [outRate_def, tsum_fintype, swapRate]
  · simp [outRate_def, tsum_fintype, reverseRate_apply, swapRate]
  · simp [outRate_def, tsum_fintype, swapRate]

/-! ### Partial balance with infinite outflows -/

/-- Rates on three states: `q 0 1 = 1`, `q 1 0 = 0`, and every rate to or from `2` is `⊤`. -/
noncomputable def topRate (i j : Fin 3) : ℝ≥0∞ :=
  if i = 2 ∨ j = 2 then ⊤ else if i = 0 ∧ j = 1 then 1 else 0

/-- The unit weights are balanced for `topRate`, they satisfy the partial balance equations on
`{0, 1}`, and the outflow from `0` is infinite; yet their restriction to `{0, 1}` is not balanced
for the truncated rates. -/
theorem not_isBalanced_truncate_topRate :
    IsBalanced topRate 1 ∧
      (∀ j ∈ ({0, 1} : Set (Fin 3)), (1 : Fin 3 → ℝ≥0∞) j * ∑' k, ({0, 1}ᶜ : Set (Fin 3)).indicator
        (topRate j) k = ∑' k, ({0, 1}ᶜ : Set (Fin 3)).indicator (fun k ↦ 1 * topRate k j) k) ∧
      (1 : Fin 3 → ℝ≥0∞) 0 * outRate topRate 0 = ⊤ ∧
      ¬ IsBalanced (truncate topRate {0, 1}) (({0, 1} : Set (Fin 3)).indicator 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isBalanced_iff]
    intro j
    fin_cases j <;> simp [outRate_def, tsum_fintype, Fin.sum_univ_three, topRate]
  · intro j hj
    rcases hj with rfl | rfl <;>
      simp [tsum_fintype, Fin.sum_univ_three, Set.indicator_apply, topRate]
  · simp [outRate_def, tsum_fintype, Fin.sum_univ_three, topRate]
  · intro h
    have h0 := isBalanced_iff.1 h 0
    simp [outRate_def, tsum_fintype, Fin.sum_univ_three, Set.indicator_apply, truncate_apply_of_mem,
      topRate] at h0

/-! ### Truncating the single-server queue -/

/-- The rates of the single-server queue on `ℕ` with arrival rate `1` and service rate `2`. -/
noncomputable def queueRate (i j : ℕ) : ℝ≥0∞ :=
  if j = i + 1 then 1 else if i = j + 1 then 2 else 0

/-- The geometric weights `2⁻ⁿ` are in detailed balance for the single-server queue. -/
theorem detailedBalance_queueRate (j k : ℕ) :
    2⁻¹ ^ j * queueRate j k = 2⁻¹ ^ k * queueRate k j := by
  have h : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  have up (n : ℕ) : queueRate n (n + 1) = 1 := by simp [queueRate]
  have down (n : ℕ) : queueRate (n + 1) n = 2 := by
    simp [queueRate, show n ≠ n + 2 by omega]
  rcases eq_or_ne k (j + 1) with rfl | hk
  · rw [up, down, pow_succ, mul_assoc, h, mul_one]
  rcases eq_or_ne j (k + 1) with rfl | hj
  · rw [up, down, pow_succ, mul_assoc, h, mul_one]
  simp [queueRate, hk, hj]

/-- The geometric weights `2⁻ⁿ` are balanced for the single-server queue. -/
theorem isBalanced_queueRate : IsBalanced queueRate fun n ↦ 2⁻¹ ^ n :=
  isBalanced_of_detailedBalance fun j k _ ↦ detailedBalance_queueRate j k

/-- The geometric weights restricted to `{0, …, K}` are balanced for the rates of the queue
truncated to `{0, …, K}`. -/
theorem isBalanced_truncate_queueRate (K : ℕ) :
    IsBalanced (truncate queueRate (Set.Iic K)) ((Set.Iic K).indicator fun n ↦ 2⁻¹ ^ n) :=
  isBalanced_truncate_of_detailedBalance fun j k _ ↦ detailedBalance_queueRate j k

end TauCeti.Examples.RateBalance
