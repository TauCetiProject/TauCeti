/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Basic
public import TauCeti.Examples.Analysis.BoundedVariation.FedererCriterionLine
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# A partition of the line that is not a weighted cluster

The union of the intervals `(1/(2k+1), 1/(2k))`, for `k ≥ 1`, already has infinite Euclidean
perimeter in `(0,1)`. A continuously differentiable weight has a positive lower density bound
on `[0,1]`, so the same set has infinite weighted perimeter. It and its complement therefore
cannot be the cells of a weighted cluster, including for the standard Gaussian weight.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti.Examples.FedererCriterionLine

/-- The alternating intervals have infinite weighted perimeter already in `(0,1)`. -/
theorem weightedPerimeter_eq_top {W : ℝ → ℝ} (hW : ContDiff ℝ 1 W) :
    weightedPerimeter W unitIoo intervals = ∞ := by
  obtain ⟨m, hm, hbound⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_forall_le'
    (Real.continuous_exp.comp hW.continuous.neg).continuousOn fun x _ ↦ Real.exp_pos (-W x)
  have hu : LocallyIntegrableOn (intervals.indicator (1 : ℝ → ℝ)) unitIoo volume :=
    locallyIntegrableOn_indicator_const measurableSet_intervals.nullMeasurableSet 1
  have hle := mul_totalVariationOn_le_weightedVariation (Ω := unitIoo) (m := ⟨m, hm.le⟩)
    hW hu fun x hx ↦ by
      have hx' : x ∈ Ioo (0 : ℝ) 1 := coe_unitIoo ▸ hx
      exact hbound x ⟨hx'.1.le, hx'.2.le⟩
  have hm0 : (⟨m, hm.le⟩ : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 hm.ne'
  rw [← perimeter_def, ← weightedPerimeter_def, perimeter_eq_top,
    ENNReal.mul_top (ENNReal.coe_ne_zero.2 hm0)] at hle
  exact top_le_iff.1 hle

/-- An alternating interval cell and its complement are not a two-cell weighted cluster.
This applies to the standard Gaussian weight by `TauCeti.contDiff_gaussianWeight`. -/
theorem not_exists_cluster_intervals_compl {W : ℝ → ℝ} (hW : ContDiff ℝ 1 W) :
    ¬ ∃ C : Cluster W 2, C.cell = ![intervals, intervalsᶜ] := by
  rintro ⟨C, hC⟩
  have hle := weightedPerimeter_mono (W := W) (s := intervals) (Ω' := unitIoo) (Ω := ⊤) le_top
  have hfinite : weightedPerimeter W ⊤ intervals < ∞ := by
    simpa only [hC, Matrix.cons_val_zero] using C.weightedPerimeter_lt_top 0
  exact (not_lt_of_ge ((weightedPerimeter_eq_top hW).ge.trans hle)) hfinite

end TauCeti.Examples.FedererCriterionLine
