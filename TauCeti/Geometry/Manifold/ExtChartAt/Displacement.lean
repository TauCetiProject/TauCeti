/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Displacements in an extended chart

Write `φ` for the preferred extended chart at `p`. The map `TauCeti.extChartAtSymmAdd I p`
takes a displacement `y` in the model space to `φ⁻¹ (φ p + y)`. The two inverse identities
hold on the chart target and source, respectively.

## Main results

* `TauCeti.extChartAt_extChartAtSymmAdd` reads off the displaced coordinates.
* `TauCeti.extChartAtSymmAdd_extChartAt_sub` recovers a point from its displacement.
* `TauCeti.continuousAt_extChartAtSymmAdd_zero` gives continuity at zero displacement.
* `TauCeti.eventually_extChartAt_add_mem_target` shows that small displacements from an
  interior point stay in the chart target.
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {p x : M} {y : E}

variable (I) in
/-- Apply the inverse of the extended chart `φ` at `p` to `φ p + y`. -/
noncomputable def extChartAtSymmAdd (p : M) (y : E) : M :=
  (extChartAt I p).symm (extChartAt I p p + y)

/-- Evaluate the displacement map in the preferred extended chart. -/
theorem extChartAtSymmAdd_apply :
    extChartAtSymmAdd I p y = (extChartAt I p).symm (extChartAt I p p + y) := by
  rw [extChartAtSymmAdd]

/-- Zero displacement gives the base point. -/
@[simp]
theorem extChartAtSymmAdd_zero : extChartAtSymmAdd I p 0 = p := by
  simp [extChartAtSymmAdd_apply]

/-- A displacement landing in the chart target gives a point of the source. -/
theorem extChartAtSymmAdd_mem_source (hy : extChartAt I p p + y ∈ (extChartAt I p).target) :
    extChartAtSymmAdd I p y ∈ (extChartAt I p).source := by
  rw [extChartAtSymmAdd_apply]
  exact (extChartAt I p).map_target hy

/-- Reading a point in the chart recovers its prescribed coordinates on the target. -/
theorem extChartAt_extChartAtSymmAdd (hy : extChartAt I p p + y ∈ (extChartAt I p).target) :
    extChartAt I p (extChartAtSymmAdd I p y) = extChartAt I p p + y := by
  rw [extChartAtSymmAdd_apply, (extChartAt I p).right_inv hy]

/-- A point of the chart source is recovered from its displacement from the base point. -/
theorem extChartAtSymmAdd_extChartAt_sub (hx : x ∈ (extChartAt I p).source) :
    extChartAtSymmAdd I p (extChartAt I p x - extChartAt I p p) = x := by
  rw [extChartAtSymmAdd_apply, add_sub_cancel, (extChartAt I p).left_inv hx]

/-- The displacement map is continuous wherever the displaced coordinates lie in the target. -/
theorem continuousAt_extChartAtSymmAdd (hy : extChartAt I p p + y ∈ (extChartAt I p).target) :
    ContinuousAt (extChartAtSymmAdd I p) y :=
  (continuousAt_extChartAt_symm'' hy).comp (f := fun z ↦ extChartAt I p p + z)
    (continuousAt_const.add continuousAt_id)

/-- The displacement map is continuous at zero, including at a boundary point. -/
theorem continuousAt_extChartAtSymmAdd_zero : ContinuousAt (extChartAtSymmAdd I p) 0 :=
  continuousAt_extChartAtSymmAdd (by simp)

/-- All sufficiently small displacements from an interior point stay in the chart target. -/
theorem eventually_extChartAt_add_mem_target (hp : I.IsInteriorPoint p) :
    ∀ᶠ y : E in 𝓝 0, extChartAt I p p + y ∈ (extChartAt I p).target := by
  have ht := mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 hp)
  exact ((continuous_const.add continuous_id).tendsto' _ _ (add_zero _)).eventually ht

end TauCeti
