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

The half-period translations of the Jacobi theta functions give the Neville shifts
`nevilleTheta_s_add_jacobiK`, `nevilleTheta_c_add_jacobiK`, `nevilleTheta_d_add_jacobiK`,
and `nevilleTheta_n_add_jacobiK` (DLMF §20.2). These yield
`jacobiSnTau_add_jacobiK`, `jacobiCnTau_add_jacobiK`, and `jacobiDnTau_add_jacobiK`
in terms of the Glaisher quotients `cd`, `sd`, and `nd` (DLMF Table 22.4.3).
The quotients `cd` and `sd` agree with `cn / dn` and `sn / dn` away from zeros of
the Neville theta `θ_n`, where cancelling the common denominator is valid.
-/

public section

open scoped Real

namespace TauCeti

/-- With nonzero scale, `u ↦ u + K` shifts the normalized theta argument by `π/2`. -/
theorem add_jacobiK_div_jacobiThetaThree_sq_of_ne_zero {τ : ℂ}
    (h : jacobiThetaThree 0 τ ≠ 0) (u : ℂ) :
    (u + jacobiK τ) / jacobiThetaThree 0 τ ^ 2 = u / jacobiThetaThree 0 τ ^ 2 + π / 2 := by
  rw [jacobiK_def, add_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 h)]

/-- The quarter-period translation of Neville's `θ_s` to a multiple of `θ_c`
(DLMF 20.2.11). -/
theorem nevilleTheta_s_add_jacobiK (τ u : ℂ) :
    nevilleTheta .s τ (u + jacobiK τ) =
      (jacobiThetaThree 0 τ / jacobiThetaFour 0 τ) * nevilleTheta .c τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h3 : jacobiThetaThree 0 τ ≠ 0 := jacobiThetaThree_zero_ne_zero hτ
  rw [nevilleTheta_s, nevilleTheta_c, add_jacobiK_div_jacobiThetaThree_sq_of_ne_zero h3,
    jacobiThetaOne_add_pi_div_two, deriv_jacobiThetaOne_zero]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, h3, jacobiThetaFour_zero_ne_zero hτ]

/-- The quarter-period translation of Neville's `θ_c` to a multiple of `θ_s`
(DLMF 20.2.12). -/
theorem nevilleTheta_c_add_jacobiK (τ u : ℂ) :
    nevilleTheta .c τ (u + jacobiK τ) =
      -(jacobiThetaFour 0 τ / jacobiThetaThree 0 τ) * nevilleTheta .s τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h3 : jacobiThetaThree 0 τ ≠ 0 := jacobiThetaThree_zero_ne_zero hτ
  rw [nevilleTheta_c, nevilleTheta_s, add_jacobiK_div_jacobiThetaThree_sq_of_ne_zero h3,
    jacobiThetaTwo_add_pi_div_two, deriv_jacobiThetaOne_zero]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, h3, jacobiThetaFour_zero_ne_zero hτ]

/-- The quarter-period translation of Neville's `θ_d` to a multiple of `θ_n`
(DLMF 20.2.14). -/
theorem nevilleTheta_d_add_jacobiK (τ u : ℂ) :
    nevilleTheta .d τ (u + jacobiK τ) =
      (jacobiThetaFour 0 τ / jacobiThetaThree 0 τ) * nevilleTheta .n τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h3 : jacobiThetaThree 0 τ ≠ 0 := jacobiThetaThree_zero_ne_zero hτ
  rw [nevilleTheta_d, nevilleTheta_n, add_jacobiK_div_jacobiThetaThree_sq_of_ne_zero h3,
    jacobiThetaThree_add_pi_div_two]
  field_simp [h3, jacobiThetaFour_zero_ne_zero hτ]

/-- The quarter-period translation of Neville's `θ_n` to a multiple of `θ_d`
(DLMF 20.2.13). -/
theorem nevilleTheta_n_add_jacobiK (τ u : ℂ) :
    nevilleTheta .n τ (u + jacobiK τ) =
      (jacobiThetaThree 0 τ / jacobiThetaFour 0 τ) * nevilleTheta .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h3 : jacobiThetaThree 0 τ ≠ 0 := jacobiThetaThree_zero_ne_zero hτ
  rw [nevilleTheta_n, nevilleTheta_d, add_jacobiK_div_jacobiThetaThree_sq_of_ne_zero h3,
    jacobiThetaFour_add_pi_div_two]
  field_simp [h3, jacobiThetaFour_zero_ne_zero hτ]

/-- The quarter-period translation `sn(u + K) = cd(u)` (DLMF Table 22.4.3). -/
theorem jacobiSnTau_add_jacobiK (τ u : ℂ) :
    jacobiSnTau τ (u + jacobiK τ) = jacobiGlaisherTau .c .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  simp only [jacobiGlaisherTau_def, nevilleTheta_s_add_jacobiK, nevilleTheta_n_add_jacobiK]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- The quarter-period translation `cn(u + K) = -k′ sd(u)` (DLMF Table 22.4.3). -/
theorem jacobiCnTau_add_jacobiK (τ u : ℂ) :
    jacobiCnTau τ (u + jacobiK τ) = -thetaComplModulus τ * jacobiGlaisherTau .s .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  simp only [jacobiGlaisherTau_def, nevilleTheta_c_add_jacobiK, nevilleTheta_n_add_jacobiK,
    thetaComplModulus_def]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- The quarter-period translation `dn(u + K) = k′ nd(u)` (DLMF Table 22.4.3). -/
theorem jacobiDnTau_add_jacobiK (τ u : ℂ) :
    jacobiDnTau τ (u + jacobiK τ) = thetaComplModulus τ * jacobiGlaisherTau .n .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  simp only [jacobiGlaisherTau_def, nevilleTheta_d_add_jacobiK, nevilleTheta_n_add_jacobiK,
    thetaComplModulus_def]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

end TauCeti
