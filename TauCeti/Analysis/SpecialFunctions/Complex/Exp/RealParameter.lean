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
-/

public section

namespace Complex

/-- Differentiation of a complex exponential along a real parameter line. -/
theorem hasDerivAt_exp_mul_ofReal (c : ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ exp (c * r)) (c * exp (c * s)) s := by
  have h := ((hasDerivAt_id (s : ℂ)).const_mul c).cexp.comp_ofReal
  simpa [mul_comm] using h

end Complex
