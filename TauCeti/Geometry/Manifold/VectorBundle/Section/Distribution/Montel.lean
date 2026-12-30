/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Montel
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution
import TauCeti.Analysis.LocallyConvex.Montel
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompactSupport.Topology
import TauCeti.Geometry.Manifold.VectorBundle.Section.FixedLocus
import TauCeti.Geometry.Manifold.VectorBundle.Section.Montel

/-!
# The bundle tests form a Montel space

Let `V` be a smooth real vector bundle of finite rank over a boundaryless Hausdorff `σ`-compact
manifold `M` with a finite-dimensional model. Every closed bounded set of bundle tests of `V` is
compact (`TauCeti.BundleTest.instMontelSpace`): the tests in it are supported in one compact set
(`TauCeti.BundleTest.exists_compacts_forall_tsupport_subset_of_isVonNBounded`), and the space of all
smooth sections has this property (`ContMDiffSection.montelSpace_frameTopology`).

## References

* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Academic Press, 1967,
  Chapter 34.
-/

public section

open Bundle ContMDiffSection Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti.BundleTest

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- **The bundle tests form a Montel space**: closed bounded sets of bundle tests of a bundle of
finite rank over a boundaryless Hausdorff `σ`-compact manifold are compact. -/
instance instMontelSpace : MontelSpace ℝ (BundleTest I F V) := by
  refine ⟨fun s hs hb ↦ ?_⟩
  let U (x : M) : Opens M := ⟨_, (trivializationAt F V x).open_baseSet⟩
  have hU (x : M) : (U x : Set M) ⊆ (trivializationAt F V x).baseSet := subset_rfl
  have hcover (x : M) : ∃ y, x ∈ U y := ⟨x, mem_baseSet_trivializationAt F V x⟩
  let _ := frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x) U hU
  have := montelSpace_frameTopology (I := I) (fun x : M ↦ trivializationAt F V x) U hU hcover
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K, hK⟩ := exists_compacts_forall_tsupport_subset_of_isVonNBounded hb
  -- `s` is the image of a closed bounded set of smooth sections supported in `K`.
  let j := ofCompactlySupported I F V ∘ ofSupportedIn (I := I) (F := F) (V := V) (n := ∞) K
  -- `j` is the embedding of `K`-supported sections followed by the homeomorphism onto the tests.
  have hj : IsEmbedding j := by
    let _ := compactlySupportedTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x) U hU
    have h := (ofCompactlySupportedCLE (fun x : M ↦ trivializationAt F V x) U hU
      hcover).toHomeomorph.isEmbedding.comp
        (isEmbedding_ofSupportedIn (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x) U hU K)
    rwa [ContinuousLinearEquiv.coe_toHomeomorph, ← ContinuousLinearEquiv.coe_toLinearEquiv,
      ofCompactlySupportedCLE_toLinearEquiv] at h
  have : MontelSpace ℝ (supportedIn I F ∞ V K) := .of_isClosedEmbedding
    (supportedIn I F ∞ V K).subtypeL (isClosed_supportedIn (fun x : M ↦ trivializationAt F V x) U hU
      hcover K.isCompact.isClosed).isClosedEmbedding_subtypeVal
  have hrange : s ⊆ range j := fun t ht ↦ ⟨⟨((ofCompactlySupported I F V).symm t).val,
    mem_supportedIn.2 (by rw [tsupport_def]; exact hK t ht)⟩, BundleTest.ext fun x ↦ by
      simp only [j, Function.comp_apply, coe_ofCompactlySupported]
      rw [ofSupportedIn_apply]⟩
  rw [← hj.isCompact_preimage_iff hrange]
  refine MontelSpace.isCompact_of_isClosed_of_isVonNBounded ℝ (hs.preimage hj.continuous) ?_
  let jL : supportedIn I F ∞ V K →ₗ[ℝ] BundleTest I F V :=
    (ofCompactlySupported I F V).toLinearMap ∘ₗ ofSupportedIn K
  have hjL : IsInducing jL := hj.isInducing
  rw [hjL.isVonNBounded_iff]
  exact hb.subset (image_preimage_subset _ _)

end TauCeti.BundleTest
