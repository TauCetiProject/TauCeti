/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.LowerBounds
import TauCeti.Topology.MetricSpace.GromovHausdorff.Diameter

/-!
# Two measured intervals compared with a point

The diameter estimate is sharp for `[-1, 1]` with mass at the midpoint. For `[0, 1]` with mass
at the left endpoint, forgetting the measure strictly decreases the distance to a point.
-/

open MeasureTheory Set Metric GromovHausdorff TauCeti
open scoped ENNReal

-- At `a = -1` the diameter is two and both distances are one. At `a = 0` the
-- Gromov–Hausdorff distance is only one half, while the measured distance is still one.
example {a : ℝ} (ha : -1 ≤ a) (ha' : a ≤ 0) :
    let x : Icc a 1 := ⟨0, ha', zero_le_one⟩
    letI : Nonempty (Icc a 1) := ⟨x⟩
    diam (univ : Set (Icc a 1)) = 1 - a ∧ ghDist (Icc a 1) Unit = (1 - a) / 2 ∧
      ghpDist (Measure.dirac x) (Measure.dirac ()) = 1 := by
  intro x
  have : Nonempty (Icc a 1) := ⟨x⟩
  have hd : diam (univ : Set (Icc a 1)) = 1 - a := by
    rw [← isometry_subtypeVal.diam_range, Subtype.range_coe, Real.diam_Icc (ha'.trans zero_le_one)]
  refine ⟨hd, by rw [ghDist_eq_diam_div_two_of_subsingleton, hd], ?_⟩
  have h : (⨆ z, edist x z) = 1 := by
    refine le_antisymm (iSup_le fun z ↦ ?_) ?_
    · rw [Subtype.edist_eq, edist_dist, Real.dist_eq, ENNReal.ofReal_le_one]
      simpa [x] using (abs_le.mpr ⟨ha.trans z.property.1, z.property.2⟩)
    · let y : Icc a 1 := ⟨1, ha'.trans zero_le_one, le_rfl⟩
      refine le_iSup_of_le y ?_
      rw [Subtype.edist_eq, edist_dist, Real.dist_eq]
      simp [x, y]
  rw [ghpDist_def, ghpEDist_dirac_dirac_of_subsingleton, h, min_eq_left le_add_self,
    ENNReal.toReal_one]
