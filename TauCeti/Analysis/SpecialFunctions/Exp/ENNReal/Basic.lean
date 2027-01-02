/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.ENNReal.Real

/-!
# The real exponential in `ℝ≥0∞`

Read in `ℝ≥0∞` through `ENNReal.ofReal`, the exponential still turns sums into products. In
particular the factors `exp (-a)` and `exp a` are mutually inverse, so an exponential weight can be
removed from an estimate between `ℝ≥0∞`-valued quantities.

## Main results

* `ENNReal.ofReal_exp_add`: `exp (a + b) = exp a * exp b` in `ℝ≥0∞`.
* `ENNReal.ofReal_exp_neg_mul_ofReal_exp_mul`: `exp (-a) * (exp a * b) = b` for `b : ℝ≥0∞`, which
  may be infinite.
-/

public section

open Real

open scoped ENNReal

namespace ENNReal

/-- The exponential of a sum is the product of the exponentials, in `ℝ≥0∞`. -/
theorem ofReal_exp_add (a b : ℝ) :
    ENNReal.ofReal (exp (a + b)) = ENNReal.ofReal (exp a) * ENNReal.ofReal (exp b) := by
  rw [exp_add, ENNReal.ofReal_mul (exp_pos _).le]

/-- The factors `exp (-a)` and `exp a` cancel in `ℝ≥0∞`. -/
theorem ofReal_exp_neg_mul_ofReal_exp_mul (a : ℝ) (b : ℝ≥0∞) :
    ENNReal.ofReal (exp (-a)) * (ENNReal.ofReal (exp a) * b) = b := by
  rw [← mul_assoc, ← ofReal_exp_add, neg_add_cancel, exp_zero, ENNReal.ofReal_one, one_mul]

/-- A Gaussian weight with nonnegative denominator is at most one, including at zero
where Lean defines division by zero to be zero. -/
theorem ofReal_exp_neg_sq_div_le_one (x : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal (exp (-(x ^ 2) / s)) ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hs))

end ENNReal
