/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sum

/-!
# Disjoint unions of smooth embeddings

Two immersions `f : M → N` and `g : M' → N'`, with the same source model and the same
finite-dimensional target model, define an immersion `M ⊕ M' → N ⊕ N'`
(`Manifold.IsImmersion.sumMap`), and two smooth embeddings define a smooth embedding
(`Manifold.IsSmoothEmbedding.sumMap`).

For immersions with a common complement this is proved in formal-math-library/quantum-topology
(`EmbeddingAux.isImmersionOfComplement_sumMap`). Here the target model is finite-dimensional, and
the complements of the two immersions need not be given.
-/

public section

open Function Set Topology
open TauCeti
open scoped ContDiff Manifold

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E E' H G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G} {n : ℕ∞ω}
  {M M' N N' : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H M'] [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J n N] [TopologicalSpace N'] [ChartedSpace G N'] [IsManifold J n N']
  {f : M → N} {g : M' → N'}

/-- Two immersions with the same source model and the same finite-dimensional target model define an
immersion of the disjoint unions. -/
theorem IsImmersion.sumMap (hf : IsImmersion I J n f) (hg : IsImmersion I J n g) :
    IsImmersion I J n (Sum.map f g) := by
  have := hf.isManifold
  have := hg.isManifold
  have hl : IsImmersion I J n (Sum.inl ∘ f : M → N ⊕ N') :=
    isImmersion_isLocalDiffeomorphAt_comp (fun _ ↦ isLocalDiffeomorph_sumInl _) hf
  have hr : IsImmersion I J n (Sum.inr ∘ g : M' → N ⊕ N') :=
    isImmersion_isLocalDiffeomorphAt_comp (fun _ ↦ isLocalDiffeomorph_sumInr _) hg
  refine isImmersion_iff_forall_isImmersionAt.2 ?_
  rintro (x | y)
  · refine (isImmersionAt_comp_isLocalDiffeomorphAt_iff (isLocalDiffeomorph_sumInl x)).1 ?_
    have h : Sum.map f g ∘ Sum.inl = Sum.inl ∘ f := funext fun _ ↦ Sum.map_inl ..
    rw [h]
    exact hl.isImmersionAt x
  · refine (isImmersionAt_comp_isLocalDiffeomorphAt_iff (isLocalDiffeomorph_sumInr y)).1 ?_
    have h : Sum.map f g ∘ Sum.inr = Sum.inr ∘ g := funext fun _ ↦ Sum.map_inr ..
    rw [h]
    exact hr.isImmersionAt y

/-- Two smooth embeddings with the same source model and the same finite-dimensional target model
define a smooth embedding of the disjoint unions. -/
theorem IsSmoothEmbedding.sumMap (hf : IsSmoothEmbedding I J n f) (hg : IsSmoothEmbedding I J n g) :
    IsSmoothEmbedding I J n (Sum.map f g) :=
  ⟨hf.isImmersion.sumMap hg.isImmersion,
    (IsEmbedding.inl.comp hf.isEmbedding).sumElim_of_separatedNhds
      (IsEmbedding.inr.comp hg.isEmbedding) ⟨range Sum.inl, range Sum.inr, isOpen_range_inl,
        isOpen_range_inr, range_comp_subset_range _ _, range_comp_subset_range _ _,
        isCompl_range_inl_range_inr.disjoint⟩⟩

end Manifold
