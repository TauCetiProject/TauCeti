/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Lévy–Prokhorov distance between point masses

Two unit point masses can be matched at the distance between their atoms, or discarded at
cost one. This computes the measure term in a common embedding of two spaces with Dirac laws.
-/

public section

open Metric
open scoped ENNReal

namespace MeasureTheory

/-- The Lévy–Prokhorov edistance between two Dirac measures is at most the edistance of their atoms,
truncated at one, whatever the σ-algebra. -/
theorem levyProkhorovEDist_dirac_dirac_le {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (x y : X) :
    levyProkhorovEDist (Measure.dirac x) (Measure.dirac y) ≤ min (edist x y) 1 := by
  refine le_min ?_ ?_
  · simpa using (Measure.dirac x).levyProkhorovEDist_map_le_of_edist_le
      (F := fun _ ↦ x) (G := fun _ ↦ y) measurable_const.aemeasurable
      measurable_const.aemeasurable (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  · simpa using levyProkhorovEDist_le_max_measure_univ (Measure.dirac x) (Measure.dirac y)

/-- The Lévy–Prokhorov edistance between two Dirac measures is the edistance of their atoms,
truncated at one. Measurable singletons suffice even if open sets need not be measurable. -/
@[simp]
theorem levyProkhorovEDist_dirac_dirac {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (x y : X) :
    levyProkhorovEDist (Measure.dirac x) (Measure.dirac y) = min (edist x y) 1 := by
  refine le_antisymm (levyProkhorovEDist_dirac_dirac_le x y) ?_
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  by_contra! h
  obtain ⟨hd, h1⟩ := lt_min_iff.mp h
  have hy : y ∉ thickening r.toReal {x} := by
    rw [mem_thickening_iff_exists_edist_lt, ENNReal.ofReal_toReal hd.ne_top]
    simpa [edist_comm y x] using hd.le.not_gt
  have hm := left_measure_le_of_levyProkhorovEDist_lt hr (measurableSet_singleton x)
  simp [Measure.dirac_apply, hy, h1.not_ge] at hm

end MeasureTheory
