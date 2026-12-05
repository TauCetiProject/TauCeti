/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Modulus
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product

/-!
# Quarter-period translations of the Jacobian elliptic functions

The half-period translations of the Jacobi theta functions give
`jacobiSnTau_add_jacobiK`, `jacobiCnTau_add_jacobiK`, and `jacobiDnTau_add_jacobiK`
(DLMF Table 22.4.3). The right sides for `sn` and `cn` use the Glaisher quotients
`cd` and `sd`. These agree with `cn / dn` and `sn / dn` away from zeros of the
Neville theta `θ_n`, where cancelling the common denominator is valid.
-/

public section

open scoped Real

namespace TauCeti

/-- With nonzero scale, `u ↦ u + K` shifts the normalized theta argument by `π/2`. -/
theorem add_jacobiK_div_jacobiThetaThree_sq_of_ne_zero {τ : ℂ}
    (h : jacobiThetaThree 0 τ ≠ 0) (u : ℂ) :
    (u + jacobiK τ) / jacobiThetaThree 0 τ ^ 2 = u / jacobiThetaThree 0 τ ^ 2 + π / 2 := by
  rw [jacobiK_def, add_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 h)]

/-- The shifted Neville theta `θ_n(u + K)` is the normalized `θ₃` from the
Jacobi theta half-period identity (DLMF 20.2.14). -/
theorem nevilleTheta_n_add_jacobiK (τ u : ℂ) :
    nevilleTheta .n τ (u + jacobiK τ) =
      jacobiThetaThree (u / jacobiThetaThree 0 τ ^ 2) τ / jacobiThetaFour 0 τ := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ, jacobiThetaThree_undef _ hτ]
  have h3 : jacobiThetaThree 0 τ ≠ 0 := jacobiThetaThree_zero_ne_zero hτ
  rw [nevilleTheta_n, add_jacobiK_div_jacobiThetaThree_sq_of_ne_zero h3,
    jacobiThetaFour_add_pi_div_two]

/-- The quarter-period translation `sn(u + K) = cd(u)` (DLMF Table 22.4.3). -/
theorem jacobiSnTau_add_jacobiK (τ u : ℂ) :
    jacobiSnTau τ (u + jacobiK τ) = jacobiGlaisherTau .c .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  have h3 : jacobiThetaThree 0 τ ≠ 0 := jacobiThetaThree_zero_ne_zero hτ
  simp only [jacobiGlaisherTau_def, nevilleTheta_n_add_jacobiK, nevilleTheta_s, nevilleTheta_c,
    nevilleTheta_d, add_jacobiK_div_jacobiThetaThree_sq_of_ne_zero h3,
    jacobiThetaOne_add_pi_div_two, deriv_jacobiThetaOne_zero]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- The quarter-period translation `cn(u + K) = -k′ sd(u)` (DLMF Table 22.4.3). -/
theorem jacobiCnTau_add_jacobiK (τ u : ℂ) :
    jacobiCnTau τ (u + jacobiK τ) = -thetaComplModulus τ * jacobiGlaisherTau .s .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  have h3 : jacobiThetaThree 0 τ ≠ 0 := jacobiThetaThree_zero_ne_zero hτ
  simp only [jacobiGlaisherTau_def, nevilleTheta_n_add_jacobiK, nevilleTheta_c, nevilleTheta_s,
    nevilleTheta_d, add_jacobiK_div_jacobiThetaThree_sq_of_ne_zero h3,
    jacobiThetaTwo_add_pi_div_two, deriv_jacobiThetaOne_zero, thetaComplModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- The quarter-period translation `dn(u + K) = k′ / dn(u)` (DLMF Table 22.4.3). -/
theorem jacobiDnTau_add_jacobiK (τ u : ℂ) :
    jacobiDnTau τ (u + jacobiK τ) = thetaComplModulus τ / jacobiDnTau τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  have h3 : jacobiThetaThree 0 τ ≠ 0 := jacobiThetaThree_zero_ne_zero hτ
  simp only [jacobiGlaisherTau_def, nevilleTheta_n_add_jacobiK]
  simp only [nevilleTheta_d, nevilleTheta_n,
    add_jacobiK_div_jacobiThetaThree_sq_of_ne_zero h3, jacobiThetaThree_add_pi_div_two,
    thetaComplModulus_def]
  field_simp [jacobiThetaFour_zero_ne_zero hτ]

end TauCeti
