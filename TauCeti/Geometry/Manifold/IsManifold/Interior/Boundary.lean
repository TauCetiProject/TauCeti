/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Interior points and density of the manifold interior

A model space `H`, charted over itself, has the identity as its preferred chart. So a point of `H`
is an interior point for a model with corners `I` exactly when `I` sends it into the interior of
its range (`ModelWithCorners.isInteriorPoint_iff_mem_interior_range_self`).

The intrinsic interior of a `C^n` manifold with `n ≠ 0` is dense
(`ModelWithCorners.dense_interior`), allowing properties of its closure to be transferred to
the whole manifold.
-/

public section

open Manifold Set
open scoped ContDiff

namespace ModelWithCorners

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}

/-- On a model space, a point is an interior point exactly when the model sends it into the
interior of its range. -/
@[simp] theorem isInteriorPoint_iff_mem_interior_range_self {z : H} :
    I.IsInteriorPoint z ↔ I z ∈ interior (range I) := by
  rw [IsInteriorPoint, extChartAt_self_apply]

/-- The intrinsic interior of a `C^n` manifold with `n ≠ 0` is dense. -/
theorem dense_interior {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {n : ℕ∞ω} [IsManifold I n M] (hn : n ≠ 0) : Dense (I.interior M) := by
  intro x
  have hx := (continuousAt_extChartAt_symm (I := I) x).continuousWithinAt.mem_closure_image
    (extChartAt_target_subset_closure_interior (mem_extChartAt_target (I := I) x))
  rw [(extChartAt I x).left_inv (mem_extChartAt_source x)] at hx
  refine closure_mono ?_ hx
  rintro y ⟨z, hz, rfl⟩
  have hz' := interior_subset hz
  apply (I.isInteriorPoint_iff_of_mem_atlas hn (chart_mem_atlas H x)
    (by simpa only [extChartAt_source] using (extChartAt I x).map_target hz')).2
  rwa [← extChartAt, (extChartAt I x).right_inv hz']

end ModelWithCorners
