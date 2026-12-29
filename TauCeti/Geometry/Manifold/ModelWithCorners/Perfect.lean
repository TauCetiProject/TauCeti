/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Topology.Perfect
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Topology.Algebra.Module.PerfectSpace
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Topology.Perfect

/-!
# Manifolds modelled on nontrivial normed spaces are perfect spaces

Every charted space over a `ModelWithCorners` on a nontrivial normed space has no isolated points
(`ModelWithCorners.perfectSpace`), even when the model has boundary or corners and without any
Hausdorff assumption on the manifold: the range of the model is the closure of its open interior in
the perfect space `E`, hence perfect, and `I` is a topological embedding onto that range.

A nonempty such manifold also has infinitely many points
(`ModelWithCorners.infinite_of_nontrivial`), again without any Hausdorff assumption. For a manifold
modelled on the normed space `E` over `𝕜` itself, take the model with corners `𝓘(𝕜, E)`.
-/

public section

open Set
open scoped Filter Topology

namespace ModelWithCorners

/-- Every manifold modelled on a nontrivial normed space is a perfect space (has no isolated
points), even if it has boundary or corners or is not Hausdorff. -/
protected theorem perfectSpace {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] : PerfectSpace M := by
  have : PerfectSpace E := perfectSpace_of_module 𝕜 E
  have : PerfectSpace H :=
    I.isClosedEmbedding.perfect_range.1
      (I.range_eq_closure_interior ▸ isOpen_interior.perfect_closure)
  exact ChartedSpace.perfectSpace (H := H)

/-- A nonempty manifold, possibly with boundary and corners, modelled on a nontrivial normed space
over a nontrivially normed field has infinitely many points. -/
theorem infinite_of_nontrivial {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E] [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) [TopologicalSpace M] [ChartedSpace H M] [Nonempty M] :
    Infinite M := by
  obtain ⟨x⟩ := ‹Nonempty M›
  refine not_finite_iff_infinite.1 fun _ ↦ ?_
  -- The chart target is finite, but it is a neighbourhood of the chart point in `range I`,
  -- where that point is not isolated.
  have hfin : (extChartAt I x).target.Finite := by
    rw [← (extChartAt I x).image_source_eq_target]
    exact (toFinite _).image _
  have hacc : AccPt (extChartAt I x x) (𝓟 (range I)) :=
    (I.uniqueDiffWithinAt_image (x := chartAt H x x)).accPt
  have hiso : ((extChartAt I x).target \ {extChartAt I x x})ᶜ ∈ 𝓝 (extChartAt I x x) :=
    (hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl
  obtain ⟨z, ⟨hz, hzI⟩, hzt, hzU⟩ := ((accPt_iff_frequently.1 hacc).and_eventually
    ((eventually_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) x)).and hiso)).exists
  exact hzU ⟨hzt hzI, hz⟩

end ModelWithCorners
