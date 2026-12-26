/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RealChart
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic

/-!
# The plane in the Riemann sphere, read in the inverted real chart

The plane `ℝ × ℝ ≃ ℂ` sits in the Riemann sphere `OnePoint ℂ` as the affine chart, the points
`s + it`. Read in the real form `TauCeti.Complex.realChart (·⁻¹)` of the inverted chart `w ↦ w⁻¹`
and extended by `∞` at `0`, this inclusion is the inverse of the inverted chart of the Riemann
sphere (`OnePoint.update_coe_equivRealProdCLM_symm_realChart_inv`), hence smooth at `0`
(`OnePoint.contMDiffAt_update_coe_equivRealProdCLM_symm_realChart_inv`). This is the regularity
at `∞` asked of a map of the plane that extends to the Riemann sphere.
-/

public section

open scoped Manifold TauCeti.ComplexManifold

noncomputable section

namespace OnePoint

/-- Read in the real inverted chart `w ↦ w⁻¹` and extended by `∞` at `0`, the plane `s + it` in
the Riemann sphere is the inverse of the inverted chart. -/
theorem update_coe_equivRealProdCLM_symm_realChart_inv :
    Function.update (fun w ↦ ((Complex.equivRealProdCLM.symm
        (TauCeti.Complex.realChart (·⁻¹) w) : ℂ) : OnePoint ℂ)) 0 ∞ =
      fun w ↦ invChart.symm (Complex.equivRealProdCLM.symm w) := by
  funext w
  by_cases hw : w = 0
  · subst hw
    simp [invChart_symm_zero]
  · have hw' : Complex.equivRealProdCLM.symm w ≠ 0 := by simpa using hw
    rw [Function.update_of_ne hw, invChart_symm_of_ne_zero hw', TauCeti.Complex.realChart_apply,
      ContinuousLinearEquiv.symm_apply_apply]

/-- Read in the real inverted chart `w ↦ w⁻¹` and extended by `∞` at `0`, the plane `s + it` in
the Riemann sphere is smooth at `0`, the coordinate of `∞`. -/
theorem contMDiffAt_update_coe_equivRealProdCLM_symm_realChart_inv {n : WithTop ℕ∞} :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) n
      (Function.update (fun w ↦ ((Complex.equivRealProdCLM.symm
        (TauCeti.Complex.realChart (·⁻¹) w) : ℂ) : OnePoint ℂ)) 0 ∞) 0 := by
  rw [update_coe_equivRealProdCLM_symm_realChart_inv]
  exact (contMDiff_invChart_symm_real.comp
    Complex.equivRealProdCLM.symm.contDiff.contMDiff).contMDiffAt

end OnePoint
