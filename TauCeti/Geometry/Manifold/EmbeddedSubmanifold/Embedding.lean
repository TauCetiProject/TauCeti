/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import TauCeti.Geometry.Manifold.LocallyFlat.Smooth
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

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
  · have := lift_rank_range_of_injective ι hι
    rw [hk, Cardinal.lift_natCast] at this
    exact Cardinal.lift_eq_natCast_iff.1 this
  · rw [hΦ.mem_iff hy]
    constructor
    · intro hy0
      refine ⟨(Φ y).1, ?_⟩
      exact congrArg h.equiv (Prod.ext rfl (mem_prod.1 hy0).2.symm)
    · rintro ⟨z, hz⟩
      have : (z, (0 : F)) = Φ y := h.equiv.injective hz
      simp [← this]

/-- Every point of the image of a `C^r` embedding of a `k`-dimensional boundaryless manifold into a
boundaryless manifold is a regular point of this image. -/
theorem Manifold.IsSmoothEmbedding.regularLocus_range [I.Boundaryless] [J.Boundaryless]
    (hf : IsSmoothEmbedding J I r f) (hk : Module.rank 𝕜 E' = k) :
    regularLocus I r k (range f) = range f := by
  refine (regularLocus_subset _ _ _ _).antisymm (range_subset_iff.2 fun x ↦
    mem_regularLocus.2 ⟨mem_range_self x, ?_⟩)
  exact hf.isEmbedding.isEmbeddedSubmanifoldAt_range
    (hf.isImmersion.isImmersionOfComplement_complement x) hk
