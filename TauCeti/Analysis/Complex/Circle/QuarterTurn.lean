/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle

/-!
# The quarter turn of the unit circle

Multiplication by `Circle.exp (Real.pi / 2)` on the circle is multiplication by `Complex.I`
in the complex plane. This identity lets rotation-invariant laws relate real and imaginary
coordinate moments.
-/

public section

namespace Circle

/-- Multiplication by `exp (π / 2)` on the circle is multiplication by `I` in `ℂ`. -/
theorem coe_exp_pi_div_two_mul (z : Circle) :
    ((Circle.exp (Real.pi / 2) * z : Circle) : ℂ) = Complex.I * z := by
  rw [Circle.coe_mul, Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I]

end Circle
