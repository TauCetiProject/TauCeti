/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Functions constant along the segments of an open set

Any two points of a preconnected open subset of a locally convex real space are joined by a chain
of segments inside it, since every point has a convex neighbourhood in it. So a function which
agrees at the two ends of every such segment is constant.

## Main results

* `IsPreconnected.apply_eq_of_segment_subset`: a function on a preconnected open subset of a locally
  convex real space which agrees at the two ends of every segment inside it is constant.
-/

public section

/-- **Constancy along segments.** A function on a preconnected open subset `U` of a locally convex
real space which takes the same value at the two ends of every segment contained in `U` is
constant. -/
theorem IsPreconnected.apply_eq_of_segment_subset {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [LocallyConvexSpace ℝ E] {U : Set E} (hU : IsPreconnected U)
    (hUo : IsOpen U) {X : Type*} {f : U → X}
    (hf : ∀ u v : U, segment ℝ (u : E) v ⊆ U → f u = f v) (u v : U) : f u = f v := by
  have := isPreconnected_iff_preconnectedSpace.1 hU
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace
    ((IsLocallyConstant.iff_eventually_eq f).2 fun u ↦ ?_) u v
  obtain ⟨s, ⟨hs, hsc⟩, hsU⟩ :=
    (LocallyConvexSpace.convex_basis (𝕜 := ℝ) (u : E)).mem_iff.1 (hUo.mem_nhds u.property)
  filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds hs] with v hv
  exact (hf u v ((hsc.segment_subset (mem_of_mem_nhds hs) hv).trans hsU)).symm
