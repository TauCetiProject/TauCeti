/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# Nonempty manifolds of positive dimension are infinite

A nonempty manifold modelled, through a model with corners, on a nontrivial normed space over a
nontrivially normed field has infinitely many points (`ModelWithCorners.infinite_of_nontrivial`).
For a manifold modelled on the normed space `E` over `𝕜` itself, take the model with corners
`𝓘(𝕜, E)`.
-/

public section

open Set
open scoped Filter Topology

/-- A nonempty manifold, possibly with boundary and corners, modelled on a nontrivial normed space
over a nontrivially normed field has infinitely many points. -/
theorem ModelWithCorners.infinite_of_nontrivial {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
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
