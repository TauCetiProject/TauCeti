/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.MeasureTheory.Constructions.UnitInterval.Distance
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.LowerBounds
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.SampledDistanceLaw
import TauCeti.Topology.UnitInterval.Distance

/-!
# Distances between points sampled from the unit interval

For two uniform points of `[0, 1]`, the sampled distance has density `2 * (1 - t)`. For `[0, 1]`
with the point mass at `0`, all sampled distances vanish, as for a one-point space, although the two
spaces are at Gromov–Hausdorff–Prokhorov distance `1`.
-/

open MeasureTheory Set Metric unitInterval TauCeti
open scoped ENNReal

-- Two uniform points of `[0, 1]` are at distance more than `t` with probability `(1 - t) ^ 2` for
-- `0 ≤ t ≤ 1`, the integral of `2 * (1 - s)` over `[t, 1]`.
example {t : ℝ} (ht : 0 ≤ t) :
    ((volume : Measure I).toProbabilityMeasure.sampledDistanceLaw 2 :
      Measure (Fin 2 → Fin 2 → ℝ)) {M | t < M 0 1} = ENNReal.ofReal (1 - t) ^ 2 := by
  have hm : MeasurableSet {M : Fin 2 → Fin 2 → ℝ | t < M 0 1} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [ProbabilityMeasure.toMeasure_sampledDistanceLaw,
    Measure.map_apply continuous_distanceMatrix.measurable hm,
    ← unitInterval.volume_prod_setOf_lt_dist ht, Measure.volume_eq_prod,
    ← (measurePreserving_finTwoArrow (volume : Measure I)).measure_preimage_equiv]
  congr 1
  ext x
  simp

-- The sampled laws of `([0, 1], δ₀)` and of a point agree for every number of points, but the two
-- spaces are at distance `1`: these laws do not determine the class of a space.
example :
    (∀ k, (Measure.dirac (0 : I)).toProbabilityMeasure.sampledDistanceLaw k =
        (Measure.dirac ()).toProbabilityMeasure.sampledDistanceLaw k) ∧
      ghpEDist (Measure.dirac (0 : I)) (Measure.dirac ()) = 1 := by
  refine ⟨ProbabilityMeasure.sampledDistanceLaw_eq_of_gromovProkhorovEDist_eq_zero _ _ ?_, ?_⟩
  · exact gromovProkhorovEDist_dirac_dirac 0 ()
  · rw [ghpEDist_dirac_dirac_of_subsingleton, iSup_edist_zero, min_eq_left le_add_self]

-- No point and one point: the sampled matrix is almost surely the empty, respectively zero, matrix.
example (μ : ProbabilityMeasure I) :
    (μ.sampledDistanceLaw 0 : Measure (Fin 0 → Fin 0 → ℝ)) = Measure.dirac 0 ∧
      (μ.sampledDistanceLaw 1 : Measure (Fin 1 → Fin 1 → ℝ)) = Measure.dirac 0 :=
  ⟨μ.toMeasure_sampledDistanceLaw_of_le_one zero_le_one,
    μ.toMeasure_sampledDistanceLaw_of_le_one le_rfl⟩
