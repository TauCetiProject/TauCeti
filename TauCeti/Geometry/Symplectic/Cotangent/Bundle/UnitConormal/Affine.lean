/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.UnitConormal.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.ModelSpace
public import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.Dual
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

/-- **Covector norms of the Euclidean metric.** For the Euclidean metric of an inner product
space `E`, the norm of a covector `p` at `q` is the operator norm of `p` in `E →L[ℝ] ℝ`, its
second coordinate in the global coordinates `T*E ≃ E × (E →L[ℝ] ℝ)`. -/
theorem norm_snd_eq_norm_modelSpaceDiffeomorph_snd (z : CotangentBundle 𝓘(ℝ, E) E) :
    ‖z.snd‖ = ‖(modelSpaceDiffeomorph E z).2‖ := by
  -- The two sides are operator norms of the same functional, for the norm of the tangent space
  -- `T_q E` and for the norm of `E`; these agree through `NormedSpace.fromTangentSpace`.
  have hξ (v : E) : (modelSpaceDiffeomorph E z).2 v = z.snd v := by
    rw [modelSpaceDiffeomorph_apply]
    -- Both sides evaluate the covector `z.snd` at `v`, read once as a vector of `E` and once as a
    -- vector of `T_q E`, which is `E` by definition.
    rfl
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_)
  · have h := (modelSpaceDiffeomorph E z).2.le_opNorm (NormedSpace.fromTangentSpace z.proj v)
    rwa [hξ, ← norm_tangentSpace_vectorSpace] at h
  · have h := z.snd.le_opNorm ((NormedSpace.fromTangentSpace z.proj).symm v)
    rwa [norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply,
      NormedSpace.fromTangentSpace_symm_apply, ← hξ] at h

/-- **The unit cosphere bundle of a Euclidean space.** In the global coordinates
`T*E ≃ E × (E →L[ℝ] ℝ)`, the unit cosphere bundle of the Euclidean metric of `E` is the product of
`E` with the unit sphere of `E →L[ℝ] ℝ` for the operator norm. -/
theorem image_modelSpaceDiffeomorph_cosphereBundle :
    modelSpaceDiffeomorph E '' cosphereBundle 𝓘(ℝ, E) E = univ ×ˢ sphere 0 1 := by
  ext w
  rw [(modelSpaceDiffeomorph E).image_eq_preimage_symm, mem_preimage, mem_cosphereBundle,
    norm_snd_eq_norm_modelSpaceDiffeomorph_snd, Diffeomorph.apply_symm_apply, mem_prod,
    mem_sphere_zero_iff_norm, and_iff_right (mem_univ _)]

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
  have hrange : range (fun z ↦ (unitConormalInclusion 𝓘(ℝ, F) 𝓘(ℝ, E) k
      (fun q ↦ x + L q) z : CotangentBundle 𝓘(ℝ, E) E)) =
      cosphereBundle 𝓘(ℝ, E) E ∩ conormal 𝓘(ℝ, F) 𝓘(ℝ, E) (fun q ↦ x + L q) := by
    rw [range_comp' Subtype.val, range_unitConormalInclusion]
    exact Subtype.image_preimage_coe _ _
  rw [range_comp' (modelSpaceDiffeomorph E), hrange,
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
  -- In the plane, the unit vectors orthogonal to `v` are `w` and `-w`.
  have hsphere : ((ℝ ∙ v)ᗮ ∩ sphere (0 : E) 1 : Set E) = {w, -w} := by
    have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (hw ▸ one_ne_zero)
    ext u
    rw [mem_inter_iff, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right,
      mem_sphere_zero_iff_norm, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hvu, hu⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1
        (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hv hw0 hvu hvw)
      rw [norm_smul, hw, mul_one, Real.norm_eq_abs] at hu
      rcases (abs_eq zero_le_one).1 hu with rfl | rfl
      · exact .inl (one_smul ℝ w)
      · exact .inr (neg_one_smul ℝ w)
    · rintro (rfl | rfl)
      · exact ⟨hvw, hw⟩
      · exact ⟨by rw [inner_neg_right, hvw, neg_zero], by rw [norm_neg, hw]⟩
  refine h.trans ?_
  rw [hsphere, image_pair, map_neg]

end TauCeti.CotangentBundle
