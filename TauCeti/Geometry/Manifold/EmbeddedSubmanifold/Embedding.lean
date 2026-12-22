/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import TauCeti.Geometry.Manifold.LocallyFlat.Smooth
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# The image of an embedding is an embedded submanifold near each point

Let `f : N → M` be a topological embedding of boundaryless manifolds that is a `C^r` immersion at
`x`, and let `N` have dimension `k`. Then the image of `f` is a `C^r` embedded `k`-submanifold of
`M` near `f x`, in the sense of `TauCeti.IsEmbeddedSubmanifoldAt`
(`Topology.IsEmbedding.isEmbeddedSubmanifoldAt_range`). In particular every point of the image of a
`C^r` embedding is a regular point of it (`Manifold.IsSmoothEmbedding.regularLocus_range`).
-/

public section

open Set Topology
open scoped ContDiff Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {r : ℕ∞ω} {k : ℕ} {f : N → M} {x : N}

open Manifold TauCeti

/-- The image of a topological embedding `f` of a `k`-dimensional boundaryless manifold into a
boundaryless manifold, which is a `C^r` immersion at `x`, is a `C^r` embedded `k`-submanifold near
`f x`. -/
theorem Topology.IsEmbedding.isEmbeddedSubmanifoldAt_range [I.Boundaryless] [J.Boundaryless]
    (hf : IsEmbedding f) (h : IsImmersionAtOfComplement F J I r f x)
    (hk : Module.rank 𝕜 E' = k) : IsEmbeddedSubmanifoldAt I r k (range f) (f x) := by
  obtain ⟨Φ, hx, hΦ, hs, hs'⟩ :=
    exists_contMDiffOn_isSliceChart_of_isEmbedding_of_isImmersionAtOfComplement hf h
  rw [J.range_eq_univ] at hΦ
  let ι : E' →ₗ[𝕜] E := h.equiv.toLinearMap ∘ₗ LinearMap.inl 𝕜 E' F
  have hι : Function.Injective ι := h.equiv.injective.comp LinearMap.inl_injective
  refine isEmbeddedSubmanifoldAt_iff.2 ⟨LinearMap.range ι,
    Φ.transHomeomorph h.equiv.toHomeomorph, ?_, hx, isSliceChart_iff.2 fun y hy ↦ ?_,
    h.equiv.contDiff.contMDiff.comp_contMDiffOn hs,
    hs'.comp h.equiv.symm.contDiff.contMDiff.contMDiffOn fun y hy ↦ hy⟩
  · exact (LinearEquiv.ofInjective ι hι).rank_eq_natCast_iff.1 hk
  · -- Both sides say that the second coordinate of `Φ y` vanishes.
    rw [OpenPartialHomeomorph.transHomeomorph_source] at hy
    rw [hΦ.mem_iff hy, OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply,
      SetLike.mem_coe, LinearMap.mem_range]
    simp only [ι, LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply,
      ContinuousLinearEquiv.coe_toHomeomorph, LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv, h.equiv.injective.eq_iff, mem_prod, mem_univ,
      mem_singleton_iff, true_and]
    exact ⟨fun hy0 ↦ ⟨(Φ y).1, Prod.ext rfl hy0.symm⟩, by rintro ⟨z, hz⟩; rw [← hz]⟩

/-- Every point of the image of a `C^r` embedding of a `k`-dimensional boundaryless manifold into a
boundaryless manifold is a regular point of this image. -/
theorem Manifold.IsSmoothEmbedding.regularLocus_range [I.Boundaryless] [J.Boundaryless]
    (hf : IsSmoothEmbedding J I r f) (hk : Module.rank 𝕜 E' = k) :
    regularLocus I r k (range f) = range f := by
  refine (regularLocus_subset _ _ _ _).antisymm (range_subset_iff.2 fun x ↦
    mem_regularLocus.2 ⟨mem_range_self x, ?_⟩)
  exact hf.isEmbedding.isEmbeddedSubmanifoldAt_range
    (hf.isImmersion.isImmersionOfComplement_complement x) hk
