/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.AffineSubspace
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Measurability of affine subspaces

Over a complete nontrivially normed field, an affine subspace with finite-dimensional direction of
a torsor over a Hausdorff topological vector space is closed, hence measurable whenever the ambient
space has measurable open sets.
-/

public section

namespace AffineSubspace

/-- An affine subspace with finite-dimensional direction is measurable. -/
theorem measurableSet_of_finiteDimensional {𝕜 V P : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup V] [TopologicalSpace V] [T2Space V]
    [Module 𝕜 V] [ContinuousSMul 𝕜 V] [AddTorsor V P] [TopologicalSpace P]
    [IsTopologicalAddTorsor P] [MeasurableSpace P] [OpensMeasurableSpace P]
    (s : AffineSubspace 𝕜 P) [FiniteDimensional 𝕜 s.direction] : MeasurableSet (s : Set P) := by
  have := IsTopologicalAddTorsor.to_isTopologicalAddGroup V P
  exact (s.isClosed_direction_iff.1 s.direction.isClosed_of_finiteDimensional).measurableSet

end AffineSubspace
