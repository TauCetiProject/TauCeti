/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Chebyshev polynomials on the imaginary axis

The point `sinh y * i` of the imaginary axis is `cos (π / 2 - y i)`, so
`T n (sinh y * i) = cos (n (π / 2 - y i))`, and the modulus of a complex cosine is at least the
absolute value of the hyperbolic sine of its imaginary part. Hence
`|sinh (n y)| ≤ |T n (sinh y * i)|`: on the imaginary axis the Chebyshev polynomials grow
exponentially in `|n|`. This lower bound controls the node polynomial of the Chebyshev points at a
point `i b`, and so the error of interpolating a function with poles at `± i b` at those points.

## Main declarations

* `Polynomial.Chebyshev.abs_sinh_mul_le_norm_T_complex_sinh_mul_I`: for every integer `n` and real
  `y`, `|sinh (n y)| ≤ ‖T n (sinh y * i)‖`.
-/

public section

namespace Polynomial.Chebyshev

open Complex

/-- On the imaginary axis the Chebyshev polynomial `T n` grows exponentially:
`|sinh (n y)| ≤ ‖T n (sinh y * i)‖` for every integer `n` and real `y`. -/
theorem abs_sinh_mul_le_norm_T_complex_sinh_mul_I (n : ℤ) (y : ℝ) :
    |Real.sinh (n * y)| ≤ ‖(T ℂ n).eval (Real.sinh y * I)‖ := by
  have h : (Real.sinh y * I : ℂ) = cos (Real.pi / 2 - y * I) := by
    rw [cos_pi_div_two_sub, sin_mul_I, ofReal_sinh]
  rw [h, T_complex_cos]
  refine le_of_eq_of_le ?_ (abs_sinh_im_le_norm_cos _)
  simp [Real.sinh_neg]

end Polynomial.Chebyshev
