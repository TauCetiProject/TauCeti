/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic

/-!
# The minimal stretch for the flat metric of an open subset

Let `E` and `F` be real inner product spaces of finite dimension and let `Ω ⊆ E` be open, with the
flat Riemannian metrics. The tangent spaces of `Ω` and `F` are isometric to `E` and `F`, so the
minimal stretch (`LinearMap.minimalStretch`) of a map between tangent spaces is its minimal stretch
as a map `E → F`. The corresponding statement for the operator norm is
`TauCeti.Manifold.norm_clm_tangentSpace_open_vectorSpace`.

## Main results

* `TauCeti.Manifold.minimalStretch_tangentSpace_open_vectorSpace`: the minimal stretch for the flat
  metrics on the tangent spaces is the minimal stretch in the vector spaces.
-/

public section

open Bundle TopologicalSpace
open scoped Manifold TauCeti

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For the flat Riemannian metrics of an open subset `Ω` of `E` and of `F`, the minimal stretch of
a map between tangent spaces is its minimal stretch as a map `E →ₗ[ℝ] F`. -/
theorem Manifold.minimalStretch_tangentSpace_open_vectorSpace {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {Ω : Opens E} (x : Ω) (y : F)
    (A : E →ₗ[ℝ] F) :
    LinearMap.minimalStretch (E := TangentSpace 𝓘(ℝ, E) x) (F := TangentSpace 𝓘(ℝ, F) y) A =
      A.minimalStretch := by
  let eE : TangentSpace 𝓘(ℝ, E) x ≃ₗᵢ[ℝ] E :=
    (tangentSpaceOpenLinearIsometryEquiv Ω x).trans (fromTangentSpaceₗᵢ (x : E))
  let eF : TangentSpace 𝓘(ℝ, F) y ≃ₗᵢ[ℝ] F := fromTangentSpaceₗᵢ y
  -- Both isometries are the identity on vectors, so `eF ∘ A` and `A ∘ eE` are the same map.
  have hE (v : TangentSpace 𝓘(ℝ, E) x) : eE v = v := by
    simp only [eE, LinearIsometryEquiv.trans_apply, coe_tangentSpaceOpenLinearIsometryEquiv,
      tangentSpaceOpenEquiv_apply]
    exact fromTangentSpaceₗᵢ_apply (x : E) v
  have hF (v : TangentSpace 𝓘(ℝ, F) y) : eF v = v := fromTangentSpaceₗᵢ_apply y v
  have h : (eF : TangentSpace 𝓘(ℝ, F) y →ₗ[ℝ] F) ∘ₗ A =
      A ∘ₗ (eE : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] E) :=
    LinearMap.ext fun v ↦ (hF (A v)).trans (congrArg A (hE v)).symm
  exact (LinearMap.minimalStretch_linearIsometryEquiv_comp (E := TangentSpace 𝓘(ℝ, E) x) eF
    A).symm.trans ((congrArg _ h).trans (LinearMap.minimalStretch_comp_linearIsometryEquiv A eE))

end TauCeti
