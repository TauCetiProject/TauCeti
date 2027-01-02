/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.MeasureTheory.Measure.Hausdorff.LocalInverse

/-!
# Local finiteness of Hausdorff measure in the coordinates of a chart

Hausdorff measure on a manifold without a metric is read in an extended chart. If it is finite there
for a subset `Z` of the target of a partial homeomorphism `e : X → Y`, defined on a normed space and
with `C¹` inverse, then `e⁻¹(Z)` has locally finite Hausdorff measure, since the inverse of `e` is
locally Lipschitz in the chart. In particular, on a `C¹` manifold, local finiteness of Hausdorff
measure near a point does not depend on the chart in which it is read, since the changes of charts
are locally Lipschitz.

## Main results

* `OpenPartialHomeomorph.exists_mem_nhds_hausdorffMeasure_preimage_inter_ne_top`: the preimage of a
  set of finite Hausdorff measure has finite Hausdorff measure near each point of the source.
* `TauCeti.exists_mem_nhds_hausdorffMeasure_extChartAt_image_inter_ne_top`: finiteness of
  Hausdorff measure near a point, read in one chart containing it, implies it in every other chart
  containing it.
-/

public section

open Filter MeasureTheory Set
open scoped Manifold Topology

/-- **Local finiteness of Hausdorff measure in the coordinates of a chart.** Let `e : X → Y` be a
partial homeomorphism from a real normed space to a manifold, with `C¹` inverse. If the target of
`e` lies in the domain of the chart at `y`, and the part of `Z` in it has finite `d`-dimensional
Hausdorff measure in the extended chart at `y`, then `e⁻¹(Z)` has finite `d`-dimensional Hausdorff
measure near every point of the source. -/
theorem OpenPartialHomeomorph.exists_mem_nhds_hausdorffMeasure_preimage_inter_ne_top
    {X E H Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Y]
    [ChartedSpace H Y] [IsManifold I 1 Y] (e : OpenPartialHomeomorph X Y)
    (he : ContMDiffOn I 𝓘(ℝ, X) 1 e.symm e.target) {Z : Set Y} {y : Y}
    (hy : e.target ⊆ (chartAt H y).source) {d : ℝ} (hd : 0 ≤ d)
    (hZ : μH[d] (extChartAt I y '' (Z ∩ e.target)) ≠ ⊤) {p : X} (hp : p ∈ e.source) :
    ∃ U ∈ 𝓝 p, μH[d] (e ⁻¹' Z ∩ U) ≠ ⊤ := by
  have hep : e p ∈ (chartAt H y).source := hy (e.map_source hp)
  -- The inverse of the coordinate expression of `e` is `C¹` on the range of the model, which is
  -- convex, hence Lipschitz near the point in that range.
  have hg : ContDiffWithinAt ℝ 1 (e.symm ∘ (extChartAt I y).symm) (range I)
      (extChartAt I y (e p)) :=
    ((contMDiffAt_iff_source_of_mem_source hep).1
      (he.contMDiffAt (e.open_target.mem_nhds (e.map_source hp)))).contDiffWithinAt
  obtain ⟨K, t, ht, hK⟩ := hg.exists_lipschitzOnWith I.convex_range
  have hf : Tendsto (extChartAt I y ∘ e) (𝓝 p) (𝓝[range I] (extChartAt I y (e p))) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuousAt_extChartAt' (by simpa using hep)).comp
      (e.continuousAt hp), .of_forall fun q ↦ by simp⟩
  obtain ⟨U, hU, hZU⟩ := hK.exists_mem_nhds_hausdorffMeasure_preimage_inter_ne_top (hf ht)
    (by
      filter_upwards [e.open_source.mem_nhds hp] with q hq
      have hq' : e q ∈ (extChartAt I y).source := by simpa using hy (e.map_source hq)
      simp only [Function.comp_apply, (extChartAt I y).left_inv hq', e.left_inv hq])
    hd (ne_top_of_le_ne_top hZ (measure_mono inter_subset_left))
  refine ⟨U ∩ e.source, inter_mem hU (e.open_source.mem_nhds hp),
    ne_top_of_le_ne_top hZU (measure_mono fun q hq ↦ ⟨?_, hq.2.1⟩)⟩
  exact mem_image_of_mem _ ⟨hq.1, e.map_source hq.2.2⟩

namespace TauCeti

/-- **Local finiteness of Hausdorff measure does not depend on the chart.** On a `C¹` manifold, let
the image of `Z ∩ U` in the extended chart at `y` have finite `d`-dimensional Hausdorff measure, and
let `U` be a neighbourhood of a point `y'` in the domains of the charts at `y` and at `y''`. Then
for some neighbourhood `U'` of `y'` the image of `Z ∩ U'` in the extended chart at `y''` has finite
`d`-dimensional Hausdorff measure. -/
theorem exists_mem_nhds_hausdorffMeasure_extChartAt_image_inter_ne_top {E H Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Y]
    [ChartedSpace H Y] [IsManifold I 1 Y] {Z U : Set Y} {y y' y'' : Y} (hU : U ∈ 𝓝 y')
    (hy' : y' ∈ (chartAt H y).source) (hy'' : y' ∈ (chartAt H y'').source) {d : ℝ} (hd : 0 ≤ d)
    (hZ : μH[d] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) :
    ∃ U' ∈ 𝓝 y', μH[d] (extChartAt I y'' '' (Z ∩ U')) ≠ ⊤ := by
  set φ := extChartAt I y
  have hy's : y' ∈ φ.source := by rwa [extChartAt_source]
  -- The change of charts is `C¹` on the range of the model, hence Lipschitz near `φ y'` there.
  have hg : ContDiffWithinAt ℝ 1 (extChartAt I y'' ∘ φ.symm) (range I) (φ y') :=
    contDiffWithinAt_ext_coord_change y'' y
      ⟨φ.map_source hy's, show φ.symm (φ y') ∈ (extChartAt I y'').source by
        rwa [φ.left_inv hy's, extChartAt_source]⟩
  obtain ⟨K, t, ht, hK⟩ := hg.exists_lipschitzOnWith I.convex_range
  have hf : Tendsto φ (𝓝 y') (𝓝[range I] (φ y')) :=
    tendsto_nhdsWithin_iff.2 ⟨continuousAt_extChartAt' hy's, .of_forall fun q ↦ by simp [φ]⟩
  refine ⟨U ∩ φ.source ∩ φ ⁻¹' t, inter_mem (inter_mem hU (extChartAt_source_mem_nhds' hy's))
    (hf ht), ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hd (ENNReal.coe_ne_top (r := K))) hZ) ?_⟩
  refine (measure_mono ?_).trans (((hK.mono inter_subset_right).hausdorffMeasure_image_le hd).trans
    (mul_le_mul_right (measure_mono inter_subset_left) _))
  rintro _ ⟨x, ⟨hxZ, ⟨hxU, hxs⟩, hxt⟩, rfl⟩
  exact ⟨φ x, ⟨mem_image_of_mem _ ⟨hxZ, hxU⟩, hxt⟩,
    by simp only [Function.comp_apply, φ.left_inv hxs]⟩

end TauCeti
