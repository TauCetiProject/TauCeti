/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.CommonSpace
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval.Affine
import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Shrinking intervals converge in Gromov–Hausdorff–Prokhorov distance

The intervals `[0, 1 + 1 / (n + 1)]` with their uniform measures converge to `[0, 1]` with Lebesgue
measure for the Gromov–Hausdorff–Prokhorov distance. All of them lie in `ℝ`, where the Hausdorff
distances to `[0, 1]` are at most `1 / (n + 1)` and the measures converge weakly, so
`TauCeti.tendsto_ghpEDist_zero_of_isometry` applies, and the classes converge in the
Gromov–Hausdorff–Prokhorov space. No interval of the sequence equals `[0, 1]`: the images in a
common space need only converge.
-/

public section

open MeasureTheory Set Metric Filter Topology TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Examples.ShrinkingIntervals

/-- The uniform probability measure on the interval `[0, 1 + 1 / (n + 1)]`. -/
noncomputable def uniformIcc (n : ℕ) : Measure (Icc (0 : ℝ) (1 + 1 / (n + 1))) :=
  (uniformMeasure 0 (1 + 1 / (n + 1))).comap (↑)

/-- The image of `uniformIcc n` in `ℝ` is the uniform measure on `[0, 1 + 1 / (n + 1)]`. -/
@[simp]
theorem map_uniformIcc (n : ℕ) :
    (uniformIcc n).map Subtype.val = uniformMeasure 0 (1 + 1 / (n + 1)) :=
  Measure.map_comap_subtype_coe_eq_self _ measurableSet_Icc
    (ae_iff.mp (ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ Ioc_subset_Icc_self hx))

/-- The uniform measure on `[0, 1 + 1 / (n + 1)]` is a probability measure. -/
instance isProbabilityMeasure_uniformIcc (n : ℕ) : IsProbabilityMeasure (uniformIcc n) := by
  rw [← Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable, map_uniformIcc]
  exact isProbabilityMeasure_uniformMeasure (by positivity)

/-- In `ℝ`, the interval `[0, 1 + 1 / (n + 1)]` is within Hausdorff distance `1 / (n + 1)` of
`[0, 1]`. -/
private theorem hausdorffEDist_range_le (n : ℕ) :
    hausdorffEDist (range ((↑) : Icc (0 : ℝ) (1 + 1 / (n + 1)) → ℝ))
      (range ((↑) : unitInterval → ℝ)) ≤ ENNReal.ofReal (1 / (n + 1)) := by
  have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
  simp only [Subtype.range_coe]
  refine hausdorffEDist_le_of_mem_edist (fun x hx ↦ ⟨min x 1, ⟨le_min hx.1 zero_le_one,
    min_le_right _ _⟩, ?_⟩) fun x hx ↦ ⟨x, ⟨hx.1, by linarith [hx.2]⟩, by simp⟩
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal (abs_le.2 ⟨?_, ?_⟩)
  · linarith [min_le_left x 1]
  · rcases min_choice x 1 with h | h <;> rw [h] <;> linarith [hx.2]

/-- In `ℝ`, the uniform measure on `[0, 1 + 1 / (n + 1)]` is within Lévy–Prokhorov distance
`1 / (n + 1)` of Lebesgue measure on `[0, 1]`, as its image under `x ↦ (1 + 1 / (n + 1)) x`. -/
private theorem levyProkhorovEDist_map_le (n : ℕ) :
    levyProkhorovEDist ((uniformIcc n).map Subtype.val)
      ((volume : Measure unitInterval).map Subtype.val) ≤ ENNReal.ofReal (1 / (n + 1)) := by
  have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
  have hL : (0 : ℝ) < 1 + 1 / (n + 1) := by positivity
  have hscale : uniformMeasure 0 (1 + 1 / (n + 1)) = (volume : Measure unitInterval).map
      (fun x : unitInterval ↦ (1 + 1 / (n + 1)) * (x : ℝ)) := by
    rw [uniformMeasure_eq_smul, sub_zero, ← ENNReal.ofReal_inv_of_pos hL,
      ← restrict_Ico_eq_restrict_Ioc]
    simpa only [zero_add] using (map_volume_unitInterval_add_mul (b := 0) hL).symm
  rw [map_uniformIcc, hscale]
  refine Measure.levyProkhorovEDist_map_le_of_edist_le _ (by fun_prop) (by fun_prop)
    (.of_forall fun x ↦ ?_)
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal (abs_le.2 ⟨?_, ?_⟩) <;>
    nlinarith [x.property.1, x.property.2]

/-- In `ℝ`, the intervals `[0, 1 + 1 / (n + 1)]` converge to `[0, 1]` in Hausdorff distance. -/
theorem tendsto_hausdorffEDist_range :
    Tendsto (fun n : ℕ ↦ hausdorffEDist (range ((↑) : Icc (0 : ℝ) (1 + 1 / (n + 1)) → ℝ))
      (range ((↑) : unitInterval → ℝ))) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)
    (fun _ ↦ zero_le) hausdorffEDist_range_le

/-- In `ℝ`, the uniform measures on `[0, 1 + 1 / (n + 1)]` converge weakly to Lebesgue measure on
`[0, 1]`. -/
theorem tendsto_map_uniformIcc :
    Tendsto (fun n ↦ (uniformIcc n).toProbabilityMeasure.map Subtype.val) atTop
      (𝓝 ((volume : Measure unitInterval).toProbabilityMeasure.map Subtype.val)) := by
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / (n + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  rw [ProbabilityMeasure.tendsto_iff_tendsto_levyProkhorovEDist]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) fun n ↦ ?_
  simpa only [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure] using
    levyProkhorovEDist_map_le n

/-- The uniform measures on `[0, 1 + 1 / (n + 1)]` converge to Lebesgue measure on `[0, 1]` for the
Gromov–Hausdorff–Prokhorov distance. -/
theorem tendsto_ghpEDist_uniformIcc :
    Tendsto (fun n ↦ ghpEDist (uniformIcc n) (volume : Measure unitInterval)) atTop (𝓝 0) :=
  tendsto_ghpEDist_zero_of_isometry (W := ℝ)
    (μ := fun n ↦ (uniformIcc n).toProbabilityMeasure)
    (ν := (volume : Measure unitInterval).toProbabilityMeasure) (φ := fun _ ↦ (↑)) (ψ := (↑))
    (fun _ ↦ isometry_subtypeVal) isometry_subtypeVal
    (fun _ ↦ measurable_subtypeVal.aemeasurable) measurable_subtypeVal.aemeasurable
    tendsto_hausdorffEDist_range tendsto_map_uniformIcc

/-- The classes of these spaces converge in the Gromov–Hausdorff–Prokhorov space. -/
example :
    have (n : ℕ) : Nonempty (Icc (0 : ℝ) (1 + 1 / (n + 1))) :=
      nonempty_of_isProbabilityMeasure (uniformIcc n)
    Tendsto (fun n : ℕ ↦ toGHPSpace (Icc (0 : ℝ) (1 + 1 / (n + 1)))
      (uniformIcc n).toProbabilityMeasure) atTop
      (𝓝 (toGHPSpace unitInterval (volume : Measure unitInterval).toProbabilityMeasure)) := by
  intro _
  rw [tendsto_iff_edist_tendsto_0]
  simpa only [ProbabilityMeasure.edist_toGHPSpace, Measure.coe_toProbabilityMeasure] using
    tendsto_ghpEDist_uniformIcc

/-- The images of the carriers in `ℝ` never coincide with the image of the limit. -/
example (n : ℕ) : range ((↑) : Icc (0 : ℝ) (1 + 1 / (n + 1)) → ℝ) ≠
    range ((↑) : unitInterval → ℝ) := by
  have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
  rw [Subtype.range_coe, Subtype.range_coe]
  intro h
  linarith [(h.subset (right_mem_Icc.2 (by positivity))).2]

end TauCeti.Examples.ShrinkingIntervals
