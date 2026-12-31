/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# The atlas of a charted space defined by a set of charts

Mathlib's `ChartedSpaceCore` defines a topology and a charted space structure on a type from a set
of partial equivalences with compatible domains and continuous transition maps. This file describes
the atlas of this charted space.

## Main results

* `ChartedSpaceCore.mem_atlas_iff`: the charts of the atlas are the given partial equivalences.
-/

public section

open Set

namespace ChartedSpaceCore

variable {H M : Type*} [TopologicalSpace H] (c : ChartedSpaceCore H M)

/-- An open partial homeomorphism belongs to the atlas of the charted space defined by `c` exactly
when its underlying partial equivalence is one of the charts of `c`. -/
theorem mem_atlas_iff {e : @OpenPartialHomeomorph M H c.toTopologicalSpace _} :
    letI := c.toTopologicalSpace
    letI := c.toChartedSpace
    e ∈ _root_.atlas H M ↔ e.toPartialEquiv ∈ c.atlas := by
  let := c.toTopologicalSpace
  -- By definition, the atlas consists of the charts of `c`, as open partial homeomorphisms.
  change e ∈ ⋃ (e' : _) (he : e' ∈ c.atlas), {c.openPartialHomeomorph e' he} ↔ _
  simp only [mem_iUnion, mem_singleton_iff]
  constructor
  · rintro ⟨_, he, rfl⟩
    exact he
  · exact fun he ↦ ⟨_, he, OpenPartialHomeomorph.toPartialEquiv_injective rfl⟩

end ChartedSpaceCore
