/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product

/-!
# The inversion `τ ↦ -1/τ` of Jacobi's theta functions

With `τ′ = -1/τ` and the principal square root `(-iτ)^{1/2}`, Jacobi's imaginary transformation
of the four theta functions reads (DLMF 20.7.30–20.7.33)

  `(-iτ)^{1/2} θ₁(z|τ) = -i e^{iτ′z²/π} θ₁(zτ′|τ′)`,
  `(-iτ)^{1/2} θ₂(z|τ) = e^{iτ′z²/π} θ₄(zτ′|τ′)`,
  `(-iτ)^{1/2} θ₃(z|τ) = e^{iτ′z²/π} θ₃(zτ′|τ′)`,
  `(-iτ)^{1/2} θ₄(z|τ) = e^{iτ′z²/π} θ₂(zτ′|τ′)`.

The law for `θ₃` is Mathlib's `jacobiTheta₂_functional_equation` rescaled by `z ↦ z/π`; the other
three follow from it by the half-period translations. All four hold for every `τ : ℂ`: for
`τ.im ≤ 0` both sides are the junk value `0` (for `τ = 0` because `-1/0 = 0`).

## Main results

* `TauCeti.jacobiThetaOne_neg_inv`, `TauCeti.jacobiThetaTwo_neg_inv`,
  `TauCeti.jacobiThetaThree_neg_inv`, `TauCeti.jacobiThetaFour_neg_inv`: the four laws above.
* `TauCeti.jacobiThetaTwo_zero_neg_inv`, `TauCeti.jacobiThetaThree_zero_neg_inv`,
  `TauCeti.jacobiThetaFour_zero_neg_inv`, `TauCeti.deriv_jacobiThetaOne_zero_neg_inv`: the theta
  constants at `-1/τ`.
* `TauCeti.neg_I_mul_cpow_half_ne_zero`: the factor `(-iτ)^{1/2}` of these laws is nonzero for
  `τ ≠ 0`.

## Attribution

Adapted from lean-DLMF (https://github.com/bjbraams/lean-DLMF),
`DLMF/Theta/Identities/Transformations.lean` (`jacobiThetaThreeTau_neg_inv`,
`jacobiThetaFourTau_neg_inv`, `jacobiThetaTwoTau_neg_inv`, `jacobiThetaOneTau_neg_inv`), where
they are stated for `0 < τ.im`.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §21.51.
* E. M. Stein, R. Shakarchi, *Complex Analysis*, Ch. 10, Thm. 1.6.
* NIST *Digital Library of Mathematical Functions*, 20.7.30–20.7.33.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-- **Jacobi's imaginary transformation of `θ₃`** (DLMF 20.7.32): with `τ′ = -1/τ`,
`(-iτ)^{1/2} θ₃(z|τ) = e^{iτ′z²/π} θ₃(zτ′|τ′)`, with the principal square root. -/
theorem jacobiThetaThree_neg_inv (z τ : ℂ) :
    (-I * τ) ^ (1 / 2 : ℂ) * jacobiThetaThree z τ =
      cexp (I * (-1 / τ) * z ^ 2 / π) * jacobiThetaThree (z * (-1 / τ)) (-1 / τ) := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp [jacobiThetaThree_undef]
  rw [jacobiThetaThree_def, jacobiTheta₂_functional_equation, jacobiThetaThree_def,
    show z * (-1 / τ) / π = -(z / π / τ) by field_simp, jacobiTheta₂_neg_left]
  field_simp

/-- **Jacobi's imaginary transformation of `θ₄`** (DLMF 20.7.33): with `τ′ = -1/τ`,
`(-iτ)^{1/2} θ₄(z|τ) = e^{iτ′z²/π} θ₂(zτ′|τ′)`. -/
theorem jacobiThetaFour_neg_inv (z τ : ℂ) :
    (-I * τ) ^ (1 / 2 : ℂ) * jacobiThetaFour z τ =
      cexp (I * (-1 / τ) * z ^ 2 / π) * jacobiThetaTwo (z * (-1 / τ)) (-1 / τ) := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp [jacobiThetaFour_undef, jacobiThetaTwo_undef]
  rw [← jacobiThetaThree_add_pi_div_two, jacobiThetaThree_neg_inv,
    show (z + π / 2) * (-1 / τ) = z * (-1 / τ) + π * (-1 / τ) / 2 by ring,
    jacobiThetaThree_add_pi_mul_div_two, thetaMultiplier_def, ← mul_assoc, ← exp_neg,
    ← exp_add]
  congr 2
  field_simp
  ring

/-- **Jacobi's imaginary transformation of `θ₂`** (DLMF 20.7.31): with `τ′ = -1/τ`,
`(-iτ)^{1/2} θ₂(z|τ) = e^{iτ′z²/π} θ₄(zτ′|τ′)`. -/
theorem jacobiThetaTwo_neg_inv (z τ : ℂ) :
    (-I * τ) ^ (1 / 2 : ℂ) * jacobiThetaTwo z τ =
      cexp (I * (-1 / τ) * z ^ 2 / π) * jacobiThetaFour (z * (-1 / τ)) (-1 / τ) := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp [jacobiThetaTwo_undef, jacobiThetaFour_undef]
  -- `θ₂(z|τ) = M(z|τ) θ₃(z + πτ/2|τ)` and `(z + πτ/2)τ′ = zτ′ - π/2`
  rw [← mul_inv_cancel_left₀ (thetaMultiplier_ne_zero z τ) (jacobiThetaTwo z τ),
    ← jacobiThetaThree_add_pi_mul_div_two, mul_left_comm, jacobiThetaThree_neg_inv,
    show (z + π * τ / 2) * (-1 / τ) = z * (-1 / τ) - π / 2 by field_simp; ring,
    ← jacobiThetaFour_add_pi_div_two (z * (-1 / τ) - π / 2), sub_add_cancel, thetaMultiplier_def,
    ← mul_assoc, ← exp_add]
  congr 2
  field_simp
  ring

/-- **Jacobi's imaginary transformation of `θ₁`** (DLMF 20.7.30): with `τ′ = -1/τ`,
`(-iτ)^{1/2} θ₁(z|τ) = -i e^{iτ′z²/π} θ₁(zτ′|τ′)`. -/
theorem jacobiThetaOne_neg_inv (z τ : ℂ) :
    (-I * τ) ^ (1 / 2 : ℂ) * jacobiThetaOne z τ =
      -I * cexp (I * (-1 / τ) * z ^ 2 / π) * jacobiThetaOne (z * (-1 / τ)) (-1 / τ) := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp [jacobiThetaOne_undef]
  -- `θ₁(z|τ) = -θ₂(z + π/2|τ)` and `(z + π/2)τ′ = zτ′ + πτ′/2`
  rw [← neg_neg (jacobiThetaOne z τ), ← jacobiThetaTwo_add_pi_div_two, mul_neg,
    jacobiThetaTwo_neg_inv, show (z + π / 2) * (-1 / τ) = z * (-1 / τ) + π * (-1 / τ) / 2 by ring,
    jacobiThetaFour_add_pi_mul_div_two, thetaMultiplier_def]
  have h : cexp (I * (-1 / τ) * (z + π / 2) ^ 2 / π) =
      cexp (I * (-1 / τ) * z ^ 2 / π) * cexp (I * (z * (-1 / τ)) + π * I * (-1 / τ) / 4) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  rw [h]
  field_simp

/-! ### The theta constants -/

/-- The factor `(-iτ)^{1/2}` of the theta inversion laws is nonzero for `τ ≠ 0`. -/
theorem neg_I_mul_cpow_half_ne_zero {τ : ℂ} (hτ : τ ≠ 0) : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 :=
  cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hτ))

/-- The theta constant `θ₃(0|-1/τ) = (-iτ)^{1/2} θ₃(0|τ)`, for every `τ`. -/
theorem jacobiThetaThree_zero_neg_inv (τ : ℂ) :
    jacobiThetaThree 0 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * jacobiThetaThree 0 τ := by
  simpa using (jacobiThetaThree_neg_inv 0 τ).symm

/-- The theta constant `θ₂(0|-1/τ) = (-iτ)^{1/2} θ₄(0|τ)`, for every `τ`. -/
theorem jacobiThetaTwo_zero_neg_inv (τ : ℂ) :
    jacobiThetaTwo 0 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * jacobiThetaFour 0 τ := by
  simpa using (jacobiThetaFour_neg_inv 0 τ).symm

/-- The theta constant `θ₄(0|-1/τ) = (-iτ)^{1/2} θ₂(0|τ)`, for every `τ`. -/
theorem jacobiThetaFour_zero_neg_inv (τ : ℂ) :
    jacobiThetaFour 0 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * jacobiThetaTwo 0 τ := by
  simpa using (jacobiThetaTwo_neg_inv 0 τ).symm

/-- The theta constant `θ₁′(0|-1/τ) = ((-iτ)^{1/2})³ θ₁′(0|τ)`, for every `τ`. -/
theorem deriv_jacobiThetaOne_zero_neg_inv (τ : ℂ) :
    deriv (jacobiThetaOne · (-1 / τ)) 0 =
      ((-I * τ) ^ (1 / 2 : ℂ)) ^ 3 * deriv (jacobiThetaOne · τ) 0 := by
  rw [deriv_jacobiThetaOne_zero, deriv_jacobiThetaOne_zero, jacobiThetaTwo_zero_neg_inv,
    jacobiThetaThree_zero_neg_inv, jacobiThetaFour_zero_neg_inv]
  ring

end TauCeti
