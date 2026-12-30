/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution
import TauCeti.Analysis.LocallyConvex.Montel
import TauCeti.Analysis.LocallyConvex.Reflexive
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompactSupport.Topology
import TauCeti.Geometry.Manifold.VectorBundle.Section.FixedLocus
import TauCeti.Geometry.Manifold.VectorBundle.Section.Montel

/-!
# The distributional sections form a barrelled space

Let `V` be a smooth real vector bundle of finite rank over a boundaryless Hausdorff `σ`-compact
manifold `M` with a finite-dimensional model. The continuous linear functionals on the bundle tests
of `V`, with the topology of compact convergence, form a barrelled space
(`TauCeti.BundleTest.instBarrelledSpaceDual`). For the bundle of dual densities of `V` this says
that the distributional sections `TauCeti.BundleDistribution I M F V` of `V` are barrelled. So the
closed graph theorem `LinearMap.continuous_of_isClosed_graph_of_barrelledSpace` and the
Banach–Steinhaus theorem `PolynormableSpace.banach_steinhaus` apply to linear maps out of the
distributional sections, although these are not metrizable.

Every closed bounded set of bundle tests is compact: the tests in it are supported in one compact
set, and the space of all smooth sections has this property. So the topology of compact convergence
on the functionals is the strong topology, and the strong dual of a space with this property is
barrelled (`MontelSpace.barrelledSpace_compactConvergenceCLM`).

## References

* L. Schwartz, *Théorie des distributions*, Hermann, 1966, Chapter III, §3 (the topology of the
  space of distributions).
* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Academic Press, 1967,
  Chapters 34 and 36.
-/

public section

open Bundle ContMDiffSection Set TopologicalSpace Topology
open scoped ContDiff Manifold CompactConvergenceCLM

namespace TauCeti.BundleTest

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Closed bounded sets of bundle tests are compact. -/
private theorem isCompact_of_isClosed_of_isVonNBounded {s : Set (BundleTest I F V)}
    (hs : IsClosed s) (hb : Bornology.IsVonNBounded ℝ s) : IsCompact s := by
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
  have hj : IsEmbedding j :=
    isEmbedding_ofSupportedIn (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x) U hU K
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

/-- **The functionals on bundle tests form a barrelled space**, for the topology of compact
convergence. In particular the distributional sections `TauCeti.BundleDistribution I M F V` of a
bundle of finite rank over a boundaryless Hausdorff `σ`-compact manifold are barrelled. -/
instance instBarrelledSpaceDual : BarrelledSpace ℝ (BundleTest I F V →L_c[ℝ] ℝ) :=
  have : MontelSpace ℝ (BundleTest I F V) := ⟨fun _ ↦ isCompact_of_isClosed_of_isVonNBounded⟩
  MontelSpace.barrelledSpace_compactConvergenceCLM

end TauCeti.BundleTest
