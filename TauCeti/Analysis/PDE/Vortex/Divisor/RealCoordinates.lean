/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Divisor.Normalized
public import TauCeti.Analysis.PDE.Vortex.FramedGauge.RealChart

/-!
# The normalized plane vortices in real Sobolev coordinates

For `c ∈ ℂᵐ`, `m ≥ 1`, the normalized plane vortex `y_c` of `A_m^s`
(`TauCeti.Vortex.SobolevFieldSpace.normalizedVortex`) has real coordinates `y_c - x_m` in the real
elements of `H^s(ℂ)⁴`. This file shows that these coordinates are smooth in the divisor
coefficients `c`, collisions of zeros included
(`TauCeti.Vortex.SobolevFieldSpace.contDiff_realSubRef_normalizedVortex`), and that for `s > 1`
their derivative in a direction `v ∈ ℂᵐ` has as continuous representatives the velocity
`w ↦ ∂_v y_c (w)`
(`TauCeti.Vortex.SobolevFieldSpace.continuousRepField_fderiv_realSubRef_normalizedVortex`).

## Main results

* `TauCeti.Vortex.SobolevFieldSpace.contDiff_realSubRef_normalizedVortex`: the real coordinates of
  `y_c` are smooth in `c`.
* `TauCeti.Vortex.SobolevFieldSpace.continuousRepField_fderiv_realSubRef_normalizedVortex`: their
  derivative is the velocity `∂_v y_c` read in real coordinates.
-/

public section

noncomputable section

open BesselPotentialSpace

open scoped ContDiff

namespace TauCeti.Vortex.SobolevFieldSpace

variable {m : ℕ}

/-- The real coordinates `y_c - x_m` of the normalized vortex `y_c` in `A_m^s`, `s ≥ 0`, depend
smoothly on its divisor coefficients `c ∈ ℂᵐ`, collisions of zeros included. -/
theorem contDiff_realSubRef_normalizedVortex (hm : 0 < m) (f : ContDiffBump (0 : ℝ)) {s : ℝ}
    (hs : 0 ≤ s) : ContDiff ℝ ∞ fun c ↦ (normalizedVortex hm f s c).realSubRef hs := by
  simp_rw [realSubRef_eq_realPartCLM_subRef]
  exact contDiff_pi.2 fun j ↦ (BesselPotentialSpace.realPartCLM ℂ _).contDiff.comp
    ((contDiff_apply ℝ _ j).comp (contDiff_subRef_normalizedVortex hm f hs))

/-- **The velocity of the normalized vortices in real coordinates.** For `s > 1`, the field of
continuous representatives of the derivative, in the direction `v ∈ ℂᵐ`, of the real coordinates
of the normalized vortex `y_c` of `A_m^s` is the velocity `w ↦ ∂_v y_c (w)`. -/
theorem continuousRepField_fderiv_realSubRef_normalizedVortex (hm : 0 < m)
    (f : ContDiffBump (0 : ℝ)) {s : ℝ} (hs : 1 < s) {h : 0 ≤ s} (c v : Fin m → ℂ) :
    continuousRepField (fderiv ℝ (fun c' ↦ (normalizedVortex hm f s c').realSubRef h) c v) =
      fun w ↦ fderiv ℝ (fun c' ↦ Vortex.normalizedVortex c' w) c v := by
  funext w
  -- Evaluation at `w` of the continuous representatives is a bounded linear functional.
  set T := (BoundedContinuousFunction.evalCLM ℝ w).comp (continuousRepFieldBCF (h := h) hs)
  have hT (u : Fin 4 → realSubmodule ℂ h) : T u = continuousRepField u w := by
    simp [T, continuousRepFieldBCF_apply]
  have hd := ((contDiff_realSubRef_normalizedVortex hm f h).differentiable (by simp) c).hasFDerivAt
  have hfun : (fun c' ↦ Vortex.normalizedVortex c' w) =
      fun c' ↦ referenceField f m w + T ((normalizedVortex hm f s c').realSubRef h) := by
    funext c'
    rw [hT, continuousRepField_realSubRef hs, coe_normalizedVortex, Pi.sub_apply,
      add_sub_cancel]
  have h₂ : HasFDerivAt
      (fun c' ↦ referenceField f m w + T ((normalizedVortex hm f s c').realSubRef h))
      (T.comp (fderiv ℝ (fun c' ↦ (normalizedVortex hm f s c').realSubRef h) c)) c :=
    (T.hasFDerivAt.comp c hd).const_add _
  rw [hfun, h₂.fderiv, ContinuousLinearMap.comp_apply, hT]

end TauCeti.Vortex.SobolevFieldSpace
