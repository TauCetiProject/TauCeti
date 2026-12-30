/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution
import TauCeti.Analysis.LocallyConvex.Reflexive
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Montel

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

The bundle tests form a Montel space (`TauCeti.BundleTest.instMontelSpace`). So the topology of
compact convergence on the functionals is the strong topology, and the strong dual of a locally
convex Montel space is barrelled (`MontelSpace.barrelledSpace_compactConvergenceCLM`).

## References

* L. Schwartz, *Théorie des distributions*, Hermann, 1966, Chapter III, §3 (the topology of the
  space of distributions).
* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Academic Press, 1967,
  Chapters 34 and 36.
-/

public section

open Bundle
open scoped ContDiff Manifold CompactConvergenceCLM

namespace TauCeti.BundleTest

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- **The functionals on bundle tests form a barrelled space**, for the topology of compact
convergence. In particular the distributional sections `TauCeti.BundleDistribution I M F V` of a
bundle of finite rank over a boundaryless Hausdorff `σ`-compact manifold are barrelled. -/
instance instBarrelledSpaceDual : BarrelledSpace ℝ (BundleTest I F V →L_c[ℝ] ℝ) :=
  MontelSpace.barrelledSpace_compactConvergenceCLM

end TauCeti.BundleTest
