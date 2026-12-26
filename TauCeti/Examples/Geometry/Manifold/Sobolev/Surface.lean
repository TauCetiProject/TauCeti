/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.LocalMap.WeakDeriv.Basic
public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
import TauCeti.Geometry.Manifold.Sobolev.LocalMap.WeakDeriv.Calculus
import TauCeti.Geometry.Manifold.Sobolev.Map.Surface

/-!
# Example: the map `z ↦ z²` of the plane as a Sobolev map from a surface

The holomorphic map `z ↦ z²` of `ℂ` lies in the class used for holomorphic curves
(`TauCeti.MemWkpLocMap`) and in the class of Sobolev maps between manifolds
(`TauCeti.IsSobolevMap`), for every exponent, and `du = 2z dz` is a weak differential of it in both
senses (`TauCeti.HasWeakMFDeriv`, `TauCeti.HasWeakMFDerivMap`). The second statement of each pair
is deduced from the first by the comparison for Riemann surfaces.
-/

public section

open scoped ENNReal Manifold

namespace TauCeti.SurfaceSobolevMapCheck

variable {p : ℝ≥0∞}

/-- The map `z ↦ z²` is in the local Sobolev class tested in holomorphic charts. -/
theorem memWkpLocMap_sq : MemWkpLocMap 𝓘(ℝ, ℂ) p 1 fun z : ℂ ↦ z ^ 2 :=
  (differentiable_pow 2).memWkpLocMap

/-- The map `z ↦ z²` is a Sobolev map between the real manifolds underlying `ℂ` and `ℂ`. -/
theorem isSobolevMap_sq : IsSobolevMap 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p fun z : ℂ ↦ z ^ 2 :=
  memWkpLocMap_one_iff_isSobolevMap.1 memWkpLocMap_sq

/-- The differential `2z dz` of `z ↦ z²`: at `z` it is `v ↦ 2 z v`. -/
noncomputable def sqDifferential (z : ℂ) :
    TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (z ^ 2) :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (z ^ 2)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.mul ℝ ℂ (2 * z) ∘L
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toContinuousLinearMap

/-- The value of `2z dz` on a tangent vector. -/
@[simp]
theorem fromTangentSpace_sqDifferential (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (z ^ 2) (sqDifferential z v) =
      2 * z * NormedSpace.fromTangentSpace (𝕜 := ℝ) z v := by
  simp [sqDifferential]

/-- `2z dz` is a weak differential of `z ↦ z²`, tested in holomorphic charts. -/
theorem hasWeakMFDeriv_sq : HasWeakMFDeriv 𝓘(ℝ, ℂ) (fun z : ℂ ↦ z ^ 2) sqDifferential := by
  have hc : ContDiff ℝ 1 fun z : ℂ ↦ z ^ 2 := contDiff_id.pow 2
  convert (contMDiff_iff_contDiff.2 hc).hasWeakMFDeriv le_rfl using 2 with z
  have h : HasFDerivAt (fun z : ℂ ↦ z ^ 2) (ContinuousLinearMap.mul ℝ ℂ (2 * z)) z := by
    refine ((hasDerivAt_pow 2 z).hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
    ext; simp [mul_comm]
  ext v
  rw [mfderiv_eq_fderiv, h.fderiv]
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (z ^ 2)).injective
  simp [mul_comm]

/-- `2z dz` is a weak differential of `z ↦ z²` as a map between real manifolds. -/
theorem hasWeakMFDerivMap_sq :
    HasWeakMFDerivMap 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ ↦ z ^ 2) sqDifferential :=
  (hasWeakMFDeriv_iff_hasWeakMFDerivMap.1 hasWeakMFDeriv_sq).2

end TauCeti.SurfaceSobolevMapCheck
