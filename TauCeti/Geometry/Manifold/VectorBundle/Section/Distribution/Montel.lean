/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Montel
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompactSupport.Montel

/-!
# Bundle tests form a Montel space

Let `V` be a smooth real vector bundle of finite rank over a boundaryless Hausdorff `σ`-compact
manifold `M` with a finite-dimensional model. The bundle tests of `V` form a Montel space: every
closed von Neumann bounded set of them is compact (`TauCeti.BundleTest.instMontelSpace`). By
definition they are the compactly supported smooth sections with the test topology, so this is
`ContMDiffSection.montelSpace_compactlySupportedTopology`.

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

namespace TauCeti.BundleTest

/-- **Bundle tests form a Montel space**, over a boundaryless Hausdorff `σ`-compact manifold with
finite-dimensional model and for a bundle of finite rank. -/
instance instMontelSpace : MontelSpace ℝ (BundleTest I F V) :=
  -- By definition the bundle tests are the compactly supported sections with the test topology.
  ContMDiffSection.montelSpace_compactlySupportedTopology (fun x : M ↦ trivializationAt F V x)
    (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) (fun _ ↦ subset_rfl)
    fun x ↦ ⟨x, mem_baseSet_trivializationAt F V x⟩

end TauCeti.BundleTest
