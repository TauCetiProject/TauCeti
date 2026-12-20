/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RealChart

/-!
# The Jacobian determinant of a map of the plane in real coordinates

A map `f : ℂ → ℂ` of the plane is read in the real coordinates `ℝ × ℝ ≃ ℂ` as
`TauCeti.Complex.realChart f`. The real coordinates conjugate the real derivative of `f`, whether
or not `f` is holomorphic, so its real chart has the same Jacobian determinant
(`TauCeti.Complex.det_fderiv_realChart_eq_det_fderiv`). For a map with a complex derivative `f'`
this determinant is `|f'|²` (`TauCeti.Complex.det_fderiv_realChart`).

This is what the change of variables formula in real coordinates needs for a diffeomorphism of the
plane that is not conformal, such as the flow moving the input discs of a sphere with moving ends.
-/

public section

namespace TauCeti.Complex

/-- **The real chart of a map has the Jacobian determinant of the map.** At the real coordinates
`w` of a point of `ℂ`, the real chart of `f` has the Jacobian determinant of `f` at that point: the
real coordinates conjugate the derivative. -/
theorem det_fderiv_realChart_eq_det_fderiv (f : ℂ → ℂ) (w : ℝ × ℝ) :
    (fderiv ℝ (realChart f) w).det = (fderiv ℝ f (Complex.equivRealProdCLM.symm w)).det := by
  have h : realChart f = Complex.equivRealProdCLM ∘ (f ∘ Complex.equivRealProdCLM.symm) :=
    funext (realChart_apply f)
  rw [h, ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv]
  exact LinearMap.det_conj (fderiv ℝ f (Complex.equivRealProdCLM.symm w) : ℂ →ₗ[ℝ] ℂ)
    Complex.equivRealProdCLM.toLinearEquiv

end TauCeti.Complex
