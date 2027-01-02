/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Half-order shifts of a principal power of a quotient

When the principal square root splits across the quotient `a / b`, the product
`b ^ (1/2) * a ^ (1/2)` absorbs a shift by `1/2` of the exponent of `(a / b) ^ s` into the
factor `a` (`Complex.cpow_half_mul_cpow_half_mul_div_cpow_add_half`). This is the algebra behind
the order shifts of the prefactors of the Legendre functions in
`TauCeti.Analysis.SpecialFunctions.Legendre.Branch`.
-/

public section

namespace Complex

/-- If the principal square root splits across a quotient, multiplying its shifted power
by the two square roots absorbs the half shift into the numerator. -/
theorem cpow_half_mul_cpow_half_mul_div_cpow_add_half {a b : ℂ} (hb : b ≠ 0)
    (hs : (a / b) ^ (2⁻¹ : ℂ) = a ^ (2⁻¹ : ℂ) * b ^ (-2⁻¹ : ℂ)) (s : ℂ) :
    b ^ (2⁻¹ : ℂ) * a ^ (2⁻¹ : ℂ) * (a / b) ^ (s + 2⁻¹) = a * (a / b) ^ s := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h := cpow_half_mul_self a
  rw [one_div] at h
  have h' : b ^ (2⁻¹ : ℂ) * b ^ (-2⁻¹ : ℂ) = 1 := by
    rw [← cpow_add _ _ hb, add_neg_cancel, cpow_zero]
  rw [cpow_add _ _ (div_ne_zero ha hb), hs]
  linear_combination (a / b) ^ s * (b ^ (2⁻¹ : ℂ) * b ^ (-2⁻¹ : ℂ) * h + a * h')

end Complex
