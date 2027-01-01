/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
import TauCeti.Geometry.Manifold.Immersion.Sum

/-!
# Disjoint unions of smooth embeddings

Two smooth embeddings `M → N` and `M' → N'`, with the same source model and the same
finite-dimensional target model, define a smooth embedding `M ⊕ M' → N ⊕ N'`
(`Manifold.IsSmoothEmbedding.sumMap`). For immersions see `Manifold.IsImmersion.sumMap`.
-/

public section

open Set Topology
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
