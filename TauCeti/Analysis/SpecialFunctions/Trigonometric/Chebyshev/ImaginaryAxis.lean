/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Chebyshev polynomials on the imaginary axis

The point `sinh θ * I` of the imaginary axis is `cos (π / 2 - θ * I)`, so Mathlib's
`Polynomial.Chebyshev.T_complex_cos` evaluates the Chebyshev polynomial `T n` there as
`cos (n * (π / 2 - θ * I))`. For real `y` the imaginary part of `n * (π / 2 - y * I)` is `-n y`,
and `‖cos w‖ ≥ |sinh w.im|` gives the lower bound `|sinh (n y)| ≤ ‖T n (sinh y * I)‖`: the
Chebyshev polynomials grow exponentially along the imaginary axis. This lower bound controls the
node polynomial of the Chebyshev points at a non-real point, which is what makes interpolation at
these points converge geometrically for functions with poles off `[-1, 1]`.

## Main declarations

* `TauCeti.T_complex_sinh_mul_I`: `T n (sinh θ * I) = cos (n * (π / 2 - θ * I))` for complex `θ`.
* `TauCeti.abs_sinh_mul_le_norm_eval_T`: `|sinh (n y)| ≤ ‖T n (sinh y * I)‖` for real `y`.
-/

public section

namespace TauCeti

open Complex Polynomial Polynomial.Chebyshev

/-- The Chebyshev polynomial `T n` on the imaginary axis: since `sinh θ * I = cos (π / 2 - θ * I)`,
`T n (sinh θ * I) = cos (n * (π / 2 - θ * I))`. -/
theorem T_complex_sinh_mul_I (θ : ℂ) (n : ℤ) :
    (T ℂ n).eval (sinh θ * I) = cos (n * (Real.pi / 2 - θ * I)) := by
  rw [← T_complex_cos, cos_sub, cos_pi_div_two, sin_pi_div_two, cos_mul_I, sin_mul_I]
  ring_nf

/-- The Chebyshev polynomial `T n` grows at least like `|sinh (n y)|` at the point `sinh y * I` of
the imaginary axis. -/
theorem abs_sinh_mul_le_norm_eval_T (y : ℝ) (n : ℤ) :
    |Real.sinh (n * y)| ≤ ‖(T ℂ n).eval (Real.sinh y * I)‖ := by
  have him : ((n : ℂ) * (Real.pi / 2 - y * I)).im = -(n * y) := by simp
  rw [ofReal_sinh, T_complex_sinh_mul_I, ← abs_neg, ← Real.sinh_neg, ← him]
  exact abs_sinh_im_le_norm_cos _

end TauCeti
