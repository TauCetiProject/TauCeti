/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Two-sided bounds for `1 - expNeg x` in `ℝ≥0∞`

The gap `1 - expNeg x` of the extended negative exponential is comparable to `min x 1`: it is at
most `min x 1`, and `min x 1` is at most twice the gap. Both bounds hold also at `x = ∞`. They
compare Laplace exponents `∫ (1 - exp (-f)) dΛ` with the truncated integrals `∫ min f 1 dΛ`.

## Main statements

* `ENNReal.min_le_two_mul_one_sub_expNeg`: `min x 1 ≤ 2 * (1 - expNeg x)`.
* `ENNReal.min_le_max_one_mul_one_sub_expNeg`: `min x c ≤ max c 1 * 2 * (1 - expNeg x)`.

The upper bound `ENNReal.one_sub_expNeg_le_min` is in
`TauCeti.Analysis.SpecialFunctions.Exp.Negative`.
-/

public section

open scoped ENNReal NNReal

namespace ENNReal

/-- The truncation `min x 1` is at most twice the gap `1 - expNeg x`, also at `x = ∞`. -/
theorem min_le_two_mul_one_sub_expNeg (x : ℝ≥0∞) : min x 1 ≤ 2 * (1 - (expNeg x : ℝ≥0∞)) := by
  induction x using ENNReal.recTopCoe with
  | top => norm_num
  | coe t =>
    rw [coe_expNeg_coe_eq_ofReal]
    have hreal : min 1 (t : ℝ) ≤ 2 * (1 - Real.exp (-t)) := by
      linarith [TauCeti.min_one_div_two_le_one_sub_exp_neg t.coe_nonneg]
    simpa [ofReal_sub, ofReal_mul, ofReal_min, Real.exp_nonneg, min_comm] using
      ofReal_le_ofReal hreal

/-- A bound for the truncation at any level `c`, including `c = ∞`. -/
theorem min_le_max_one_mul_one_sub_expNeg (x c : ℝ≥0∞) :
    min x c ≤ max c 1 * 2 * (1 - (expNeg x : ℝ≥0∞)) := by
  calc min x c ≤ max c 1 * min x 1 := by
        rw [mul_min, mul_one]
        exact min_le_min (le_mul_of_one_le_left' (le_max_right _ _)) (le_max_left _ _)
    _ ≤ _ := by
        rw [mul_assoc]
        gcongr
        exact min_le_two_mul_one_sub_expNeg x

end ENNReal
