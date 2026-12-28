/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# Powers of a norm are bounded by its exponential

For `0 ≤ q` and `0 < σ`, the power `‖v‖ ^ q` is at most `(q / σ) ^ q exp (σ ‖v‖)`, as an inequality
in `ℝ≥0∞` (`TauCeti.enorm_rpow_le_ofReal_mul_ofReal_exp`). This is the form of Mathlib's
`ProbabilityTheory.rpow_abs_le_mul_exp_abs` for extended norms.
-/

public section

namespace TauCeti

open scoped ENNReal

variable {E : Type*} [SeminormedAddCommGroup E] {q σ : ℝ}

/-- For `0 ≤ q` and `0 < σ`, the power `‖v‖ ^ q` is at most `(q / σ) ^ q exp (σ ‖v‖)`, as an
inequality in `ℝ≥0∞`. -/
theorem enorm_rpow_le_ofReal_mul_ofReal_exp (v : E) (hq : 0 ≤ q) (hσ : 0 < σ) :
    ‖v‖ₑ ^ q ≤ ENNReal.ofReal ((q / σ) ^ q) * ENNReal.ofReal (Real.exp (σ * ‖v‖)) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [abs_norm, abs_of_pos hσ] using
    ProbabilityTheory.rpow_abs_le_mul_exp_abs ‖v‖ hq hσ.ne'

end TauCeti
