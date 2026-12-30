/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Montel
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompactSupport.Bounded
import TauCeti.Geometry.Manifold.VectorBundle.Section.FixedLocus
import TauCeti.Geometry.Manifold.VectorBundle.Section.Montel

/-!
# Bundle tests form a Montel space

Let `V` be a smooth real vector bundle of finite rank over a boundaryless Hausdorff `σ`-compact
manifold `M` with a finite-dimensional model. The compactly supported smooth sections of `V`, with
the test topology, form a Montel space: every closed von Neumann bounded set of them is compact
(`ContMDiffSection.montelSpace_compactlySupportedTopology`, and `TauCeti.BundleTest.instMontelSpace`
for the bundle tests).

A bounded set of tests is supported in one compact set `K`
(`ContMDiffSection.exists_compacts_forall_tsupport_subset_of_isVonNBounded`). The sections supported
in `K` form a closed subspace of the Montel space of all smooth sections
(`ContMDiffSection.montelSpace_frameTopology`), and they carry the same topology as a subspace of
the tests.

## References

* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Academic Press, 1967,
  Chapter 34.
-/

public section

open Bundle Set TopologicalSpace Topology
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

namespace ContMDiffSection

/-- For a covering family of smooth frames, the compactly supported smooth sections of a
finite-rank vector bundle over a boundaryless Hausdorff `σ`-compact manifold with
finite-dimensional model form a Montel space in the test topology. -/
theorem montelSpace_compactlySupportedTopology {ι : Type*} (e : ι → Trivialization F (π F V))
    [∀ i, MemTrivializationAtlas (e i)] (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    letI := compactlySupportedTopology (I := I) (n := ∞) e U hU
    MontelSpace ℝ (compactlySupported I F ∞ V) := by
  let := frameTopology (I := I) (n := ∞) e U hU
  let := compactlySupportedTopology (I := I) (n := ∞) e U hU
  have := montelSpace_frameTopology (I := I) e U hU hcover
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H M
  refine ⟨fun s hs hb ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_compacts_forall_tsupport_subset_of_isVonNBounded e U hU hcover hb
  -- `s` is the image of a closed bounded set of sections supported in `K`.
  have hemb := isEmbedding_ofSupportedIn (I := I) (n := ∞) e U hU K
  have : MontelSpace ℝ (supportedIn I F ∞ V K) := .of_isClosedEmbedding
    (supportedIn I F ∞ V K).subtypeL
    (isClosed_supportedIn e U hU hcover K.isCompact.isClosed).isClosedEmbedding_subtypeVal
  have hrange : s ⊆ range (ofSupportedIn (I := I) (F := F) (V := V) (n := ∞) K) :=
    fun t ht ↦ ⟨⟨t, mem_supportedIn.2 (hK t ht)⟩, Subtype.ext (ofSupportedIn_apply K _)⟩
  rw [← hemb.isCompact_preimage_iff hrange]
  refine MontelSpace.isCompact_of_isClosed_of_isVonNBounded ℝ (hs.preimage hemb.continuous) ?_
  rw [hemb.isInducing.isVonNBounded_iff, image_preimage_eq_of_subset hrange]
  exact hb

end ContMDiffSection

namespace TauCeti.BundleTest

/-- **Bundle tests form a Montel space**, over a boundaryless Hausdorff `σ`-compact manifold with
finite-dimensional model and for a bundle of finite rank. -/
instance instMontelSpace : MontelSpace ℝ (BundleTest I F V) :=
  -- By definition the bundle tests are the compactly supported sections with the test topology.
  ContMDiffSection.montelSpace_compactlySupportedTopology (fun x : M ↦ trivializationAt F V x)
    (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) (fun _ ↦ subset_rfl)
    fun x ↦ ⟨x, mem_baseSet_trivializationAt F V x⟩

end TauCeti.BundleTest
