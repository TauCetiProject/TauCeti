/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.MeasureTheory.Constructions.UnitInterval.OpenPos
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.GromovProkhorov
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.LowerBounds
import TauCeti.Topology.MetricSpace.GromovHausdorff.Diameter

/-!
# Gromov–Prokhorov convergence without convergence of the classes

On `[0, 1]`, mix the point mass at `0` with a proportion `1 / (n + 1)` of Lebesgue measure. These
measures have full support and converge to a point for the Gromov–Prokhorov distance, but their
classes in the Gromov–Hausdorff–Prokhorov space stay at distance at least `1 / 2` from it, because
the carrier does not shrink.
-/

open MeasureTheory Filter Set TauCeti
open scoped ENNReal Topology unitInterval

example : ∃ μ : ℕ → ProbabilityMeasure I, (∀ n, (μ n : Measure I).support = univ) ∧
    Tendsto (fun n ↦ gromovProkhorovEDist (μ n : Measure I) (diracProba () : Measure Unit)) atTop
      (𝓝 0) ∧
    ∀ n, 1 / 2 ≤ dist (toGHPSpace I (μ n)) (toGHPSpace Unit (diracProba ())) := by
  -- the weights of the mixture
  let b (n : ℕ) : ℝ≥0∞ := ((n : ℝ≥0∞) + 1)⁻¹
  have hb (n : ℕ) : b n ≤ 1 := ENNReal.inv_le_one.2 le_add_self
  have hab (n : ℕ) : (1 - b n) + b n = 1 := tsub_add_cancel_of_le (hb n)
  have hb0 : Tendsto b atTop (𝓝 0) := by
    simpa [b] using (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
  let μ (n : ℕ) : ProbabilityMeasure I :=
    .convexComb (hab n) (diracProba 0) (volume : Measure I).toProbabilityMeasure
  have hμ (n : ℕ) : (μ n : Measure I) = (1 - b n) • Measure.dirac 0 + b n • volume :=
    (ProbabilityMeasure.toMeasure_convexComb ..).trans (by simp)
  refine ⟨μ, fun n ↦ ?_, ?_, fun n ↦ ?_⟩
  · have := Measure.isOpenPosMeasure_smul (volume : Measure I)
      (c := b n) (ENNReal.inv_ne_zero.2 (by finiteness))
    have : (μ n : Measure I).IsOpenPosMeasure :=
      (hμ n ▸ Measure.le_add_left le_rfl : b n • volume ≤ _).isOpenPosMeasure
    exact Measure.support_eq_univ
  · -- the classes converge to that of `[0, 1]` with the point mass at `0`, and for the
    -- Gromov–Prokhorov distance this space is a point
    have hLP (n : ℕ) : levyProkhorovEDist (μ n : Measure I) (Measure.dirac 0) ≤ b n := by
      refine levyProkhorovEDist_le_of_forall_le _ _ _ fun ε B hε hε' _ ↦ ?_
      have hB := Metric.self_subset_thickening (ENNReal.toReal_pos hε.ne_bot hε'.ne) B
      calc (μ n : Measure I) B = (1 - b n) * Measure.dirac 0 B + b n * volume B := by simp [hμ]
        _ ≤ 1 * Measure.dirac 0 (Metric.thickening ε.toReal B) + b n * 1 := by
            gcongr
            exacts [tsub_le_self, prob_le_one]
        _ ≤ Measure.dirac 0 (Metric.thickening ε.toReal B) + ε := by
            rw [one_mul, mul_one]
            gcongr
    have hGHP : Tendsto (fun n ↦ toGHPSpace I (μ n)) atTop (𝓝 (toGHPSpace I (diracProba 0))) := by
      refine tendsto_iff_edist_tendsto_0.2 <| tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds hb0 (fun _ ↦ zero_le) fun n ↦ ?_
      rw [ProbabilityMeasure.edist_toGHPSpace, diracProba_toMeasure]
      exact (ghpEDist_le_levyProkhorovEDist _ _).trans (hLP n)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_gromovProkhorovEDist_of_tendsto_toGHPSpace hGHP) (fun _ ↦ zero_le) fun n ↦ ?_
    simpa using
      gromovProkhorovEDist_triangle (μ n : Measure I) (Measure.dirac (0 : I)) (Measure.dirac ())
  · rw [ProbabilityMeasure.dist_toGHPSpace, ← ghDist_unitInterval_unit]
    exact ghDist_le_ghpDist _ _
