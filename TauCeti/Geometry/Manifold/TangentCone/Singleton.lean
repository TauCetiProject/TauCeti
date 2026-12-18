/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TangentCone.Basic

/-!
# The tangent cone of a point

The tangent cone `TauCeti.mtangentConeAt I {y} y` of a single point of a manifold, at that point,
contains no nonzero vector (`TauCeti.mtangentConeAt_singleton_subset`), so it spans the zero
subspace of the tangent space (`TauCeti.span_mtangentConeAt_singleton`). Read in the preferred
extended chart at `y`, the chart image of `y` is isolated among the points that the inverse chart
sends to `y`, because the inverse chart is injective on the target of the chart, which is a
neighbourhood of that image within the range of the model; and the tangent cone at an isolated
point is `{0}` (`tangentConeAt_subset_zero`).

A transversality condition `span T_y A ⊔ span T_y {y} = ⊤` therefore says that `span T_y A` is the
whole tangent space. This is how a stable manifold reduced to a point, that of a critical point of
top index of a Morse function, enters the Morse–Smale condition for a map.
-/

public section

open Filter Set Topology
open scoped Manifold

namespace TauCeti

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners 𝕜 E H}

/-- **The tangent cone of a point is zero.** The tangent cone of `{y}` at `y` contains no nonzero
vector: read in the chart at `y`, the point is isolated. -/
theorem mtangentConeAt_singleton_subset (y : M) : mtangentConeAt I {y} y ⊆ {0} := by
  rw [mtangentConeAt_def]
  refine tangentConeAt_subset_zero fun hacc ↦ ?_
  -- Near the image of `y`, a point of the model range is in the target of the chart, where the
  -- inverse of the chart is injective, so only the image of `y` itself is sent to `y`.
  obtain ⟨w, ⟨hwy, hw, hwI⟩, hwt⟩ := ((accPt_iff_frequently.1 hacc).and_eventually
    (mem_nhdsWithin_iff_eventually.1 (extChartAt_target_mem_nhdsWithin (I := I) y))).exists
  refine hwy ?_
  rw [← (extChartAt I y).right_inv (hwt hwI), mem_preimage.1 hw]

/-- The tangent cone of a point spans the zero subspace. -/
@[simp]
theorem span_mtangentConeAt_singleton (y : M) : Submodule.span 𝕜 (mtangentConeAt I {y} y) = ⊥ :=
  Submodule.span_eq_bot.2 fun _ hv ↦ mtangentConeAt_singleton_subset y hv

end TauCeti
