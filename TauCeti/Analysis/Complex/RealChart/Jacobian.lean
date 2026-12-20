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
`TauCeti.Complex.realChart f`. When `f` is only real differentiable, not holomorphic, the real
coordinates conjugate its real derivative, so its real chart has the same Jacobian determinant
(`TauCeti.Complex.det_fderiv_realChart_eq_det_fderiv`). For a map with a complex derivative `f'`
this determinant is `|f'|²` (`TauCeti.Complex.det_fderiv_realChart`).

This is what the change of variables formula in real coordinates needs for a diffeomorphism of the
plane that is not conformal, such as the flow moving the input discs of a sphere with moving ends.
-/

public section

namespace TauCeti.Complex

/-- **The real chart of a map has the Jacobian determinant of the map.** If `f` is real
differentiable at the point of `ℂ` with real coordinates `w`, its real chart has at `w` the
Jacobian determinant of `f` at that point: the real coordinates conjugate the derivative. -/
theorem det_fderiv_realChart_eq_det_fderiv {f : ℂ → ℂ} {w : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (Complex.equivRealProdCLM.symm w)) :
    (fderiv ℝ (realChart f) w).det = (fderiv ℝ f (Complex.equivRealProdCLM.symm w)).det := by
  have h : HasFDerivAt (realChart f) ((Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp
      ((fderiv ℝ f (Complex.equivRealProdCLM.symm w)).comp
        (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ))) w :=
    funext (realChart_apply f) ▸ Complex.equivRealProdCLM.hasFDerivAt.comp w
      (hf.hasFDerivAt.comp w Complex.equivRealProdCLM.symm.hasFDerivAt)
  rw [h.fderiv]
  exact LinearMap.det_conj (fderiv ℝ f (Complex.equivRealProdCLM.symm w) : ℂ →ₗ[ℝ] ℂ)
    Complex.equivRealProdCLM.toLinearEquiv

end TauCeti.Complex
