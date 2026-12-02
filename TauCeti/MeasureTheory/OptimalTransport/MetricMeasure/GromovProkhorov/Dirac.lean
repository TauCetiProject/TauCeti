/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovProkhorov

/-!
# Gromov–Prokhorov distance between Dirac laws

Dirac probability measures on distinct ambient spaces are at distance zero: each is an isometric
pushforward of the unit point mass.
-/

public section

open MeasureTheory

namespace TauCeti

private theorem gromovProkhorovEDist_dirac_unit_left {Z : Type*} [PseudoEMetricSpace Z]
    [MeasurableSpace Z] (z : Z) :
    gromovProkhorovEDist (Measure.dirac ()) (Measure.dirac z) = 0 := by
  have hc : Isometry (fun _ : Unit ↦ z) := fun i j ↦ by simp [Subsingleton.elim i j]
  simpa [Measure.map_dirac' measurable_const] using
    gromovProkhorovEDist_map_eq_zero (μ := Measure.dirac ()) hc measurable_const.aemeasurable

/-- Two Dirac laws are at zero Gromov–Prokhorov distance, irrespective of their ambient spaces. -/
@[simp] theorem gromovProkhorovEDist_dirac_dirac {X Y : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [PseudoEMetricSpace Y] [MeasurableSpace Y]
    (x : X) (y : Y) : gromovProkhorovEDist (Measure.dirac x) (Measure.dirac y) = 0 := by
  apply nonpos_iff_eq_zero.mp
  calc
    _ ≤ _ := gromovProkhorovEDist_triangle (Measure.dirac x) (Measure.dirac ()) (Measure.dirac y)
    _ = 0 := by
      rw [gromovProkhorovEDist_comm (Measure.dirac x), gromovProkhorovEDist_dirac_unit_left,
      gromovProkhorovEDist_dirac_unit_left, zero_add]

end TauCeti
