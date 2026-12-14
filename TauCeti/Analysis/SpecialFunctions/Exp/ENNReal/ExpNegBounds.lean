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

* `ENNReal.one_sub_expNeg_le_min`: `1 - expNeg x ≤ min x 1`.
* `ENNReal.min_le_two_mul_one_sub_expNeg`: `min x 1 ≤ 2 * (1 - expNeg x)`.
-/

public section

open scoped ENNReal NNReal

namespace ENNReal

/-- At a finite argument, the coercion of `expNeg` is `ENNReal.ofReal` of the real negative
exponential. -/
theorem coe_expNeg_coe_eq_ofReal (t : ℝ≥0) :
    (expNeg (t : ℝ≥0∞) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-t)) := by
  rw [expNeg_coe, ofNNReal_toNNReal]

/-- The gap `1 - expNeg x` is at most `min x 1`, also at `x = ∞`. -/
theorem one_sub_expNeg_le_min (x : ℝ≥0∞) : 1 - (expNeg x : ℝ≥0∞) ≤ min x 1 := by
  refine le_min ?_ tsub_le_self
  induction x using ENNReal.recTopCoe with
  | top => exact le_top
  | coe t =>
    rw [coe_expNeg_coe_eq_ofReal]
    have h := ofReal_le_ofReal (show 1 - Real.exp (-t) ≤ t by
      linarith [Real.one_sub_le_exp_neg (t : ℝ)])
    simpa [ofReal_sub, Real.exp_nonneg] using h

/-- The truncation `min x 1` is at most twice the gap `1 - expNeg x`, also at `x = ∞`. -/
theorem min_le_two_mul_one_sub_expNeg (x : ℝ≥0∞) : min x 1 ≤ 2 * (1 - (expNeg x : ℝ≥0∞)) := by
  induction x using ENNReal.recTopCoe with
  | top => norm_num
  | coe t =>
    rw [coe_expNeg_coe_eq_ofReal]
    have h := ofReal_le_ofReal (show min 1 (t : ℝ) ≤ 2 * (1 - Real.exp (-t)) by
      linarith [TauCeti.min_one_div_two_le_one_sub_exp_neg t.coe_nonneg])
    simpa [ofReal_sub, ofReal_mul, ofReal_min, Real.exp_nonneg, min_comm] using h

end ENNReal
