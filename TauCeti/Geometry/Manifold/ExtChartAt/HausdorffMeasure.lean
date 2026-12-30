/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.MeasureTheory.Measure.Hausdorff.LocalInverse

/-!
# Local finiteness of Hausdorff measure in the coordinates of a chart

Hausdorff measure on a manifold without a metric is read in an extended chart. If it is finite there
for a subset `Z` of the target of a partial homeomorphism `e : X → Y`, defined on a normed space and
with `C¹` inverse, then `e⁻¹(Z)` has locally finite Hausdorff measure, since the inverse of `e` is
locally Lipschitz in the chart.

## Main results

* `OpenPartialHomeomorph.exists_mem_nhds_hausdorffMeasure_preimage_inter_ne_top`: the preimage of a
  set of finite Hausdorff measure has finite Hausdorff measure near each point of the source.
-/

public section

open Filter MeasureTheory Set
open scoped Manifold Topology

/-- **Local finiteness of Hausdorff measure in the coordinates of a chart.** Let `e : X → Y` be a
partial homeomorphism from a real normed space to a manifold without boundary, with `C¹` inverse. If
the target of `e` lies in the domain of the chart at `y`, and the part of `Z` in it has finite
`d`-dimensional Hausdorff measure in the extended chart at `y`, then `e⁻¹(Z)` has finite
`d`-dimensional Hausdorff measure near every point of the source. -/
theorem OpenPartialHomeomorph.exists_mem_nhds_hausdorffMeasure_preimage_inter_ne_top
    {X E H Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace Y]
    [ChartedSpace H Y] [IsManifold I 1 Y] (e : OpenPartialHomeomorph X Y)
    (he : ContMDiffOn I 𝓘(ℝ, X) 1 e.symm e.target) {Z : Set Y} {y : Y}
    (hy : e.target ⊆ (chartAt H y).source) {d : ℝ} (hd : 0 ≤ d)
    (hZ : μH[d] (extChartAt I y '' (Z ∩ e.target)) ≠ ⊤) {p : X} (hp : p ∈ e.source) :
    ∃ U ∈ 𝓝 p, μH[d] (e ⁻¹' Z ∩ U) ≠ ⊤ := by
  have hep : e p ∈ (extChartAt I y).source := by simpa using hy (e.map_source hp)
  have hleft : (extChartAt I y).symm (extChartAt I y (e p)) = e p := (extChartAt I y).left_inv hep
  -- The inverse of the coordinate expression of `e` is `C¹`, hence Lipschitz near the point.
  have hg : ContDiffAt ℝ 1 (e.symm ∘ (extChartAt I y).symm) (extChartAt I y (e p)) := by
    refine ContMDiffAt.contDiffAt (ContMDiffAt.comp (I' := I) _ ?_ ?_)
    · rw [hleft]
      exact he.contMDiffAt (e.open_target.mem_nhds (e.map_source hp))
    · exact (contMDiffOn_extChartAt_symm y).contMDiffAt
        ((isOpen_extChartAt_target y).mem_nhds ((extChartAt I y).map_source hep))
  obtain ⟨K, t, ht, hK⟩ := hg.exists_lipschitzOnWith
  obtain ⟨U, hU, hZU⟩ := hK.exists_mem_nhds_hausdorffMeasure_preimage_inter_ne_top
    (f := extChartAt I y ∘ e) ht
    ((continuousAt_extChartAt' hep).comp (e.continuousAt hp))
    (by
      filter_upwards [e.open_source.mem_nhds hp] with q hq
      have hq' : e q ∈ (extChartAt I y).source := by simpa using hy (e.map_source hq)
      simp only [Function.comp_apply, (extChartAt I y).left_inv hq', e.left_inv hq])
    hd (ne_top_of_le_ne_top hZ (measure_mono inter_subset_left))
  refine ⟨U ∩ e.source, inter_mem hU (e.open_source.mem_nhds hp),
    ne_top_of_le_ne_top hZU (measure_mono fun q hq ↦ ⟨?_, hq.2.1⟩)⟩
  exact mem_image_of_mem _ ⟨hq.1, e.map_source hq.2.2⟩
