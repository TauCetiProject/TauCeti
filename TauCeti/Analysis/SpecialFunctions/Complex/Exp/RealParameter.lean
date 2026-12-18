/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Complex exponentials with a real parameter

The derivative of `t ↦ exp(c * t)` for a complex constant `c` is taken with respect to
real time. This is the derivative used for complex integrating factors in real-time ODEs.
Along the real line `exp(c * t)` has modulus `e^{(Re c) t}`, so it decays as `t → ∞` exactly
when `Re c < 0`.

## Main results

* `Complex.hasDerivAt_exp_mul_ofReal`: `t ↦ exp(c * t)` has derivative `c * exp(c * t)`.
* `Complex.norm_exp_mul_ofReal`: `‖exp(c * t)‖ = e^{(Re c) t}` for real `t`.
-/

public section

namespace Complex

/-- Differentiation of a complex exponential along a real parameter line. -/
theorem hasDerivAt_exp_mul_ofReal (c : ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ exp (c * r)) (c * exp (c * s)) s := by
  have h := ((hasDerivAt_id (s : ℂ)).const_mul c).cexp.comp_ofReal
  simpa [mul_comm] using h

/-- Along the real line `exp(c * t)` has modulus `e^{(Re c) t}`. -/
theorem norm_exp_mul_ofReal (c : ℂ) (t : ℝ) : ‖exp (c * t)‖ = Real.exp (c.re * t) := by
  rw [norm_exp, re_mul_ofReal]

end Complex
