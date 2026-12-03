/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.UnitConormal.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.ModelSpace
public import Mathlib.Geometry.Manifold.Riemannian.Basic
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton.TwoDim
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Cosphere.ModelSpace
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Conormal.Affine

/-!
# Unit conormal bundles of affine subspaces

Let `E` be a real inner product space with its Euclidean metric, and let `x + L(F)` be an affine
subspace of `E`, parametrized by `q ↦ x + L q` for a continuous linear map `L : F →L[ℝ] E`. In the
global coordinates `T*E ≃ E × (E →L[ℝ] ℝ)` of the cotangent bundle of `E`
(`TauCeti.CotangentBundle.modelSpaceDiffeomorph`), the covectors conormal to this affine subspace
are the pairs `(y, ξ)` with `y` in the subspace and `ξ` vanishing on the image of `L`
(`TauCeti.CotangentBundle.mem_conormal_const_add_iff`). The covector norm of the Euclidean metric
is the operator norm on `E →L[ℝ] ℝ`
(`TauCeti.CotangentBundle.norm_snd_eq_norm_modelSpaceDiffeomorph_snd`), so by the Riesz
representation the unit conormal covectors at each point of the subspace are the covectors
`⟪u, ·⟫` with `u` a unit vector orthogonal to the image of `L`. For a complete space `E`, the unit
conormal bundle is thus the product of the affine subspace with the unit sphere of its normal
space (`TauCeti.CotangentBundle.range_modelSpaceDiffeomorph_unitConormalInclusion_const_add`).

In a plane, the normal space of a line `t ↦ x + t v` is the line spanned by a unit vector `w`
orthogonal to `v`, whose unit sphere is `{w, -w}`. So the unit conormal bundle of a line in a
plane is two copies of the line, one for each unit normal covector `±⟪w, ·⟫`
(`TauCeti.CotangentBundle.range_modelSpaceDiffeomorph_unitConormalInclusion_const_add_smul`). By
contrast, the unit conormal bundle of a point is a whole circle, the cosphere fibre over it
(`TauCeti.CotangentBundle.range_unitConormalInclusion_const`).

## Main results

* `TauCeti.CotangentBundle.range_modelSpaceDiffeomorph_unitConormalInclusion_const_add`: the unit
  conormal bundle of an affine subspace `x + L(F)` is the product of the subspace with the unit
  covectors `⟪u, ·⟫`, `u ∈ (range L)ᗮ`.
* `TauCeti.CotangentBundle.range_modelSpaceDiffeomorph_unitConormalInclusion_const_add_smul`: the
  unit conormal bundle of a line in a plane is two copies of the line.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008,
  Chapter 1 (spaces of contact elements and their Legendrian submanifolds).
-/

public section

open Bundle Function Manifold Module Set Metric
open scoped Manifold InnerProductSpace

namespace TauCeti.CotangentBundle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- **The unit conormal bundle of an affine subspace.** Let `E` be a real Hilbert space with its
Euclidean metric. In the global coordinates `T*E ≃ E × (E →L[ℝ] ℝ)`, the unit conormal bundle of
the affine subspace `q ↦ x + L q` is the product of the subspace with the covectors `⟪u, ·⟫`, `u`
running over the unit vectors orthogonal to the image of `L`. -/
theorem range_modelSpaceDiffeomorph_unitConormalInclusion_const_add [CompleteSpace E] (x : E)
    (L : F →L[ℝ] E) :
    range (fun z ↦ modelSpaceDiffeomorph E
        (unitConormalInclusion 𝓘(ℝ, F) 𝓘(ℝ, E) k (fun q ↦ x + L q) z)) =
      range (fun q ↦ x + L q) ×ˢ
        (innerSL ℝ '' ((LinearMap.range (L : F →ₗ[ℝ] E))ᗮ ∩ sphere (0 : E) 1)) := by
  rw [range_comp' (modelSpaceDiffeomorph E), range_coe_unitConormalInclusion,
    image_inter (f := modelSpaceDiffeomorph E) (modelSpaceDiffeomorph E).injective,
    image_modelSpaceDiffeomorph_cosphereBundle,
    image_modelSpaceDiffeomorph_conormal_const_add, prod_inter_prod, univ_inter]
  congr 1
  ext ξ
  rw [mem_inter_iff, mem_sphere_zero_iff_norm, mem_ofPred_eq]
  refine ⟨fun ⟨h1, h0⟩ ↦ ?_, ?_⟩
  · -- A unit functional vanishing on the image of `L` is `⟪u, ·⟫` for its Riesz representative
    -- `u`, a unit vector orthogonal to that image.
    refine ⟨(InnerProductSpace.toDual ℝ E).symm ξ, ⟨?_, ?_⟩,
      InnerProductSpace.innerSL_toDual_symm ξ⟩
    · rintro _ ⟨q, rfl⟩
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
      exact congr($h0 q)
    · rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, h1]
  · rintro ⟨u, ⟨hu, h1⟩, rfl⟩
    refine ⟨by rwa [innerSL_apply_norm, ← mem_sphere_zero_iff_norm],
      ContinuousLinearMap.ext fun q ↦ ?_⟩
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply, real_inner_comm]
    exact hu _ ⟨q, rfl⟩

/-- **The unit conormal bundle of a line in a plane is two copies of the line.** Let `E` be a
real inner product space of dimension two with its Euclidean metric, `t ↦ x + t v` a line in `E`,
and `w` a unit vector orthogonal to `v`. In the global coordinates `T*E ≃ E × (E →L[ℝ] ℝ)`, the
unit conormal bundle of the line is the product of the line with the two unit normal covectors
`⟪w, ·⟫` and `-⟪w, ·⟫`. -/
theorem range_modelSpaceDiffeomorph_unitConormalInclusion_const_add_smul
    [Fact (finrank ℝ E = 2)] (x : E) {v w : E} (hv : v ≠ 0) (hw : ‖w‖ = 1)
    (hvw : ⟪v, w⟫_ℝ = 0) :
    range (fun z ↦ modelSpaceDiffeomorph E
        (unitConormalInclusion 𝓘(ℝ) 𝓘(ℝ, E) k (fun t : ℝ ↦ x + t • v) z)) =
      range (fun t : ℝ ↦ x + t • v) ×ˢ {innerSL ℝ w, -innerSL ℝ w} := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  have h := range_modelSpaceDiffeomorph_unitConormalInclusion_const_add (k := k) x
    (ContinuousLinearMap.toSpanSingleton ℝ v)
  simp only [ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.toLinearMap_toSpanSingleton, LinearMap.range_toSpanSingleton] at h
  refine h.trans ?_
  rw [orthogonal_span_singleton_inter_sphere_eq_pair hv hw hvw, image_pair, map_neg]

end TauCeti.CotangentBundle
