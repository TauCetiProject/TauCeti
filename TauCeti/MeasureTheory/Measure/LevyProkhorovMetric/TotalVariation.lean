/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# The Lévy–Prokhorov distance is at most the total variation distance

The Lévy–Prokhorov distance allows a set to be thickened before its masses under two measures are
compared, and the total variation distance does not. So the first is at most the second, for any
two measures on an extended pseudometric space with any σ-algebra. We use Mathlib's normalization,
in which the total variation distance between probability measures is at most two, not one.
-/

public section

open Metric

namespace MeasureTheory.Measure

/-- The Lévy–Prokhorov edistance of two measures is at most their total variation distance, which is
infinite unless both measures are finite. -/
theorem levyProkhorovEDist_le_etvDist {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) : levyProkhorovEDist μ ν ≤ etvDist μ ν := by
  refine levyProkhorovEDist_le_of_forall _ _ _ fun ε B hε hε' _ ↦ ?_
  have hsub : B ⊆ thickening ε.toReal B :=
    self_subset_thickening (ENNReal.toReal_pos (pos_of_gt hε).ne' hε'.ne) B
  exact ⟨B.measure_le_add_etvDist.trans (by gcongr),
    B.measure_le_add_etvDist.trans (by rw [etvDist_comm]; gcongr)⟩

end MeasureTheory.Measure
