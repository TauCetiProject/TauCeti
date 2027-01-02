/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The complex winding normalization

Multiplication by `(2πi)⁻¹` converts an imaginary part into the real normalized index
(`Complex.re_inv_two_pi_I_mul`), and dividing by `2πi` turns a real part into minus the
normalized imaginary part (`Complex.im_div_two_pi_I`), so a logarithm with negative real part
has a normalization in the upper half-plane (`Complex.im_div_two_pi_I_pos`). Integer multiples of
`2πi` determine their integer (`Complex.intCast_mul_two_pi_I_injective`).
-/

public section

namespace Complex

/-- The real part of a normalized complex winding integral is its imaginary part divided by
`2π`. -/
theorem re_inv_two_pi_I_mul (w : ℂ) :
    ((2 * (Real.pi : ℂ) * I)⁻¹ * w).re = w.im / (2 * Real.pi) := by
  simp [div_eq_inv_mul]

/-- The imaginary part after dividing by the logarithmic period `2πi`. -/
theorem im_div_two_pi_I (w : ℂ) :
    (w / (2 * Real.pi * I)).im = -w.re / (2 * Real.pi) := by
  rw [div_eq_mul_inv]
  simp [mul_im, inv_re, inv_im, normSq_apply]
  field_simp

/-- A logarithm with negative real part gives an upper-half-plane cusp coordinate. -/
theorem im_div_two_pi_I_pos {w : ℂ} (hw : w.re < 0) :
    0 < (w / (2 * Real.pi * I)).im := by
  rw [im_div_two_pi_I]
  exact div_pos (neg_pos.mpr hw) (by positivity)

/-- Integer multiples of `2πi` determine their integer. -/
theorem intCast_mul_two_pi_I_injective :
    Function.Injective fun n : ℤ ↦ (n : ℂ) * (2 * Real.pi * I) := fun _ _ h ↦
  Int.cast_injective (mul_right_cancel₀ two_pi_I_ne_zero h)

end Complex
