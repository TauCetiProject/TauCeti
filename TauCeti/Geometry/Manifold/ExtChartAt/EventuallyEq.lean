/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# Local constancy and coordinate expressions

For a map `u` between charted spaces, the coordinate expression in the preferred extended charts
at `x` determines `u` near a point `x'` of the source chart, as long as `u` maps the points near
`x'` into the target chart at `u x`. More precisely, if `y` lies in the source of that target
chart, `u` maps the points near `x'` into that chart, and the coordinate expression takes the
coordinate value of `y` near the chart image of `x'`, then `u` takes the value `y` near `x'`
(`TauCeti.eventually_eq_of_writtenInExtChartAt`). Hence, if a map is not constant near `x`, then its
coordinate expression is not constant on any neighbourhood of the chart image of `x` on which it
reads the map in the target chart (`TauCeti.exists_writtenInExtChartAt_ne_of_frequently_apply_ne`).
No continuity or differentiability of the map is assumed, and the models may have corners.
-/

public section

open Set Filter Topology

namespace TauCeti

variable {𝕜 E H M E' H' M' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M'] {u : M → M'}

/-- Let `y` lie in the chart source of `u x`. If the coordinate expression of `u` in the charts at
`x` takes the coordinate value of `y` near the chart image of a point `x'` of the chart source, and
`u` maps the corresponding points into the chart source of `u x`, then `u` takes the value `y` near
`x'`. -/
theorem eventually_eq_of_writtenInExtChartAt {x x' : M} {y : M'}
    (hy : y ∈ (extChartAt I' (u x)).source) (hx' : x' ∈ (extChartAt I x).source) {B : Set E}
    (hB : B ∈ 𝓝[range I] extChartAt I x x')
    (hBs : ∀ z ∈ B ∩ (extChartAt I x).target,
      u ((extChartAt I x).symm z) ∈ (extChartAt I' (u x)).source)
    (hw : ∀ z ∈ B ∩ (extChartAt I x).target,
      writtenInExtChartAt I I' x u z = extChartAt I' (u x) y) :
    ∀ᶠ x'' in 𝓝 x', u x'' = y := by
  filter_upwards [extChartAt_source_mem_nhds' hx',
    extChartAt_preimage_mem_nhds_of_mem_nhdsWithin hx' hB] with x'' hs hb
  have hz : extChartAt I x x'' ∈ B ∩ (extChartAt I x).target := ⟨hb, (extChartAt I x).map_source hs⟩
  have h := hw _ hz
  have hs' := hBs _ hz
  rw [(extChartAt I x).left_inv hs] at hs'
  rw [writtenInExtChartAt_apply_extChartAt hs] at h
  exact (extChartAt I' (u x)).injOn hs' hy h

/-- If `u` is not constant near `x`, then, in the charts at `x`, its coordinate expression is not
constant on any neighbourhood `B` of the chart image of `x` on which `u` is mapped into the chart
source of `u x`: it takes a value other than its value at `x` somewhere on `B`. -/
theorem exists_writtenInExtChartAt_ne_of_frequently_apply_ne {x : M}
    (hx : ∃ᶠ y in 𝓝 x, u y ≠ u x) {B : Set E} (hB : B ∈ 𝓝[range I] extChartAt I x x)
    (hBs : ∀ z ∈ B ∩ (extChartAt I x).target,
      u ((extChartAt I x).symm z) ∈ (extChartAt I' (u x)).source) :
    ∃ z ∈ B ∩ (extChartAt I x).target,
      writtenInExtChartAt I I' x u z ≠ extChartAt I' (u x) (u x) := by
  by_contra! h
  obtain ⟨y, hne, heq⟩ := (hx.and_eventually (eventually_eq_of_writtenInExtChartAt
    (mem_extChartAt_source (u x)) (mem_extChartAt_source x) hB hBs h)).exists
  exact hne heq

end TauCeti
