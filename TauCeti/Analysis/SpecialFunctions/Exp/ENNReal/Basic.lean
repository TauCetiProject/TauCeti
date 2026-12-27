/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Basic.ENNReal.Real

/-!
# The real exponential in `ℝ≥0∞`

The factors `exp (-a)` and `exp a`, read in `ℝ≥0∞` through `ENNReal.ofReal`, are mutually inverse,
so an exponential weight can be removed from an estimate between `ℝ≥0∞`-valued quantities.

## Main results

* `ENNReal.ofReal_exp_neg_mul_ofReal_exp_mul`: `exp (-a) * (exp a * b) = b` for `b : ℝ≥0∞`, which
  may be infinite.
* `ENNReal.ofReal_exp_rpow`: `ENNReal.ofReal (exp x) ^ y = ENNReal.ofReal (exp (x * y))` for real
  `x` and `y`.
-/

public section

open Real

open scoped ENNReal

namespace ENNReal

/-- The factors `exp (-a)` and `exp a` cancel in `ℝ≥0∞`. -/
theorem ofReal_exp_neg_mul_ofReal_exp_mul (a : ℝ) (b : ℝ≥0∞) :
    ENNReal.ofReal (exp (-a)) * (ENNReal.ofReal (exp a) * b) = b := by
  rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, neg_add_cancel, exp_zero,
    ENNReal.ofReal_one, one_mul]

/-- A real power of `ENNReal.ofReal (exp x)` multiplies the exponent:
`ENNReal.ofReal (exp x) ^ y = ENNReal.ofReal (exp (x * y))`. -/
theorem ofReal_exp_rpow (x y : ℝ) :
    ENNReal.ofReal (exp x) ^ y = ENNReal.ofReal (exp (x * y)) := by
  rw [ENNReal.ofReal_rpow_of_pos (exp_pos x), ← exp_mul]

end ENNReal
