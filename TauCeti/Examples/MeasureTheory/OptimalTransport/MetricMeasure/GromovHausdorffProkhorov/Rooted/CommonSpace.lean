/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.CommonSpace
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.CommonSpace

/-!
# Shrinking intervals rooted at their right ends

The intervals `[0, 1 + 1 / (n + 1)]` with their uniform measures, rooted at their right ends,
converge to `[0, 1]` with Lebesgue measure, rooted at `1`: in `ℝ` the carriers, the roots and the
measures all converge. They do not converge to `[0, 1]` rooted at its midpoint, although forgetting
the roots gives a convergent sequence with this limit. The classes in the rooted
Gromov–Hausdorff–Prokhorov space behave in the same way.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti.Examples.ShrinkingIntervals

/-- The right end of the interval `[0, 1 + 1 / (n + 1)]`. -/
noncomputable def rightEnd (n : ℕ) : Icc (0 : ℝ) (1 + 1 / (n + 1)) :=
  ⟨1 + 1 / (n + 1), right_mem_Icc.2 (by positivity)⟩

@[simp]
theorem coe_rightEnd (n : ℕ) : (rightEnd n : ℝ) = 1 + 1 / (n + 1) :=
  (rfl)

/-- Rooted at their right ends, the intervals `[0, 1 + 1 / (n + 1)]` with their uniform measures
converge to `[0, 1]` with Lebesgue measure, rooted at `1`. -/
theorem tendsto_rootedGHPEDist_uniformIcc :
    Tendsto (fun n ↦ rootedGHPEDist (uniformIcc n) (volume : Measure unitInterval) (rightEnd n) 1)
      atTop (𝓝 0) :=
  tendsto_rootedGHPEDist_zero_of_isometry (W := ℝ)
    (μ := fun n ↦ (uniformIcc n).toProbabilityMeasure)
    (ν := (volume : Measure unitInterval).toProbabilityMeasure) (φ := fun _ ↦ (↑)) (ψ := (↑))
    (fun _ ↦ isometry_subtypeVal) isometry_subtypeVal
    (fun _ ↦ measurable_subtypeVal.aemeasurable) measurable_subtypeVal.aemeasurable
    tendsto_hausdorffEDist_range
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_add 1)
    tendsto_map_uniformIcc

/-- Rooted at their right ends, the intervals `[0, 1 + 1 / (n + 1)]` with their uniform measures do
not converge to `[0, 1]` with Lebesgue measure, rooted at its midpoint, for the rooted
Gromov–Hausdorff–Prokhorov distance. -/
theorem not_tendsto_rootedGHPEDist_uniformIcc_half :
    ¬ Tendsto (fun n ↦ rootedGHPEDist (uniformIcc n) (volume : Measure unitInterval) (rightEnd n)
      unitInterval.half) atTop (𝓝 0) := by
  intro h
  -- Some point is at distance at least `1` from the right end, and none from the midpoint.
  have hfar (n : ℕ) : 1 ≤ ⨆ t, edist (rightEnd n) t := by
    refine le_iSup_of_le ⟨0, by constructor <;> positivity⟩ ?_
    rw [Subtype.edist_eq, edist_dist, Real.dist_eq, coe_rightEnd, sub_zero,
      abs_of_nonneg (by positivity), ENNReal.one_le_ofReal]
    exact le_add_of_nonneg_right (by positivity)
  have hhalf : ⨆ t, edist unitInterval.half t ≤ 2⁻¹ := by
    refine iSup_le fun t ↦ ?_
    rw [Subtype.edist_eq, edist_dist, Real.dist_eq, unitInterval.coe_half]
    exact ENNReal.ofReal_le_of_le_toReal (by simpa using by grind [t.property])
  have hle : (1 : ℝ≥0∞) ≤ 2⁻¹ + 0 := ge_of_tendsto' (h.const_add 2⁻¹) fun n ↦ by
    rw [rootedGHPEDist_comm]
    exact (hfar n).trans ((iSup_edist_le_iSup_edist_add_rootedGHPEDist _ _ _ _).trans
      (add_le_add_left hhalf _))
  exact absurd hle (by simp)

/-- The rooted classes of these spaces converge to the class of `[0, 1]` with Lebesgue measure,
rooted at `1`, and not to its class rooted at the midpoint, although these two classes have the same
unrooted class. -/
example :
    let p (n : ℕ) : RootedGHPSpace := toRootedGHPSpace _ (rightEnd n)
      (uniformIcc n).toProbabilityMeasure
    let q (t : unitInterval) : RootedGHPSpace := toRootedGHPSpace unitInterval t
      (volume : Measure unitInterval).toProbabilityMeasure
    Tendsto p atTop (𝓝 (q 1)) ∧ ¬ Tendsto p atTop (𝓝 (q unitInterval.half)) ∧
      (q 1).forgetRoot = (q unitInterval.half).forgetRoot := by
  simp only [tendsto_toRootedGHPSpace_iff_tendsto_rootedGHPEDist, Measure.coe_toProbabilityMeasure,
    RootedGHPSpace.forgetRoot_toRootedGHPSpace, and_true]
  exact ⟨tendsto_rootedGHPEDist_uniformIcc, not_tendsto_rootedGHPEDist_uniformIcc_half⟩

end TauCeti.Examples.ShrinkingIntervals
