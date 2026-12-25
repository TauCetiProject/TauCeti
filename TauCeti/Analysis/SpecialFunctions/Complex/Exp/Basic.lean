/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Cancellation of complex exponentials

Exponential factors at opposite arguments cancel, as in the scaling of Weber functions.
The complex exponential inverts the real logarithm on positive reals: `exp (log x) = x` in `ℂ`
for `x > 0`.
-/

public section

namespace Complex

/-- The exponential at `-z` cancels the exponential at `z`. -/
theorem exp_neg_mul_exp (z : ℂ) : exp (-z) * exp z = 1 := by
  rw [exp_neg, inv_mul_cancel₀ (exp_ne_zero _)]

/-- The complex exponential of the real logarithm of `x > 0` is `x`. -/
theorem exp_ofReal_log {x : ℝ} (hx : 0 < x) : exp (Real.log x : ℂ) = x := by
  rw [← ofReal_exp, Real.exp_log hx]

end Complex
