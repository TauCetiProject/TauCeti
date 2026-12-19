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
is `{0}` (`TauCeti.mtangentConeAt_singleton`), so it spans the zero subspace of the tangent space
(`TauCeti.span_mtangentConeAt_singleton`). The point `y` is not an accumulation point of `{y}`, so
the tangent cone is contained in `{0}` (`TauCeti.mtangentConeAt_subset_zero`), and it contains `0`
because the chart image of `y` lies in the chart image of `{y}`.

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

/-- **The tangent cone of a point is zero.** The tangent cone of `{y}` at `y` is `{0}`. -/
@[simp]
theorem mtangentConeAt_singleton (y : M) : mtangentConeAt I {y} y = {0} := by
  refine (mtangentConeAt_subset_zero fun hy ↦ ?_).antisymm (singleton_subset_iff.2 ?_)
  · -- No point of `{y}` other than `y` exists.
    obtain ⟨_, hne, hmem⟩ := (accPt_iff_frequently.1 hy).exists
    exact hne hmem
  · rw [mtangentConeAt_def]
    exact zero_mem_tangentConeAt (subset_closure ⟨extChartAt_to_inv y, mem_range_self _⟩)

/-- The tangent cone of a point spans the zero subspace. -/
theorem span_mtangentConeAt_singleton (y : M) : Submodule.span 𝕜 (mtangentConeAt I {y} y) = ⊥ := by
  rw [mtangentConeAt_singleton, Submodule.span_zero_singleton]

end TauCeti
