/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Continuity of the measure of a ball in its radius

For a finite measure for which every sphere about `x` is null, the measure of the open ball
`B(x, r)` is a continuous function of the radius `r`
(`MeasureTheory.Measure.continuous_measure_ball_of_measure_sphere_eq_zero`). This applies, for
instance, to every finite measure absolutely continuous with respect to an additive Haar measure on
a nontrivial finite-dimensional real normed space.

For extended metric spaces, continuity at a single real radius only needs a finite measure on
one larger ball and a null sphere at the given radius.

## Main statements

* `MeasureTheory.Measure.continuous_measure_ball_of_measure_sphere_eq_zero`: for a finite measure
  with null spheres about `x`, the measure of `ball x r` is continuous in `r`.
* `MeasureTheory.Measure.continuousAt_measure_eball_of_measure_sphere_eq_zero`: the local extended
  metric version, with finiteness on one larger ball.
* `MeasureTheory.Measure.continuousAt_measure_ball_of_measure_sphere_eq_zero`: the local
  metric version, with finiteness on one larger ball.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

namespace MeasureTheory.Measure

open Metric Filter Set

open scoped ENNReal Topology

/-- The volume of an extended metric ball is continuous in its real radius at a null sphere,
provided one larger ball has finite volume. -/
theorem continuousAt_measure_eball_of_measure_sphere_eq_zero
    {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (x : X) {r R : ℝ} (hr : r < R)
    (hR : μ (eball x (ENNReal.ofReal R)) ≠ ∞)
    (hs : μ {y | edist y x = ENNReal.ofReal r} = 0) :
    ContinuousAt (fun q : ℝ ↦ μ (eball x (ENNReal.ofReal q))) r := by
  refine tendsto_measure_of_ae_tendsto_indicator (𝓝 r) measurableSet_eball
    (fun _ ↦ measurableSet_eball) measurableSet_eball hR ?_ ?_
  · filter_upwards [gt_mem_nhds hr] with q hq
    exact eball_subset_eball (ENNReal.ofReal_le_ofReal hq.le)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hs] with y hy
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · filter_upwards [ENNReal.continuous_ofReal.continuousAt.eventually (lt_mem_nhds hlt)] with q hq
      simp [mem_eball, hlt, hq]
    · filter_upwards [ENNReal.continuous_ofReal.continuousAt.eventually (gt_mem_nhds hgt)] with q hq
      simp [mem_eball, not_lt.2 hgt.le, not_lt.2 hq.le]

/-- The measure of an open metric ball is continuous in its radius at a null sphere,
provided one larger ball has finite measure. -/
theorem continuousAt_measure_ball_of_measure_sphere_eq_zero
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (x : X) {r R : ℝ} (hrR : r < R)
    (hR : μ (ball x R) ≠ ∞) (hs : μ (sphere x r) = 0) :
    ContinuousAt (fun q : ℝ ↦ μ (ball x q)) r := by
  rcases le_or_gt 0 r with hr | hr
  · have hlevel_eq : {y | edist y x = ENNReal.ofReal r} = sphere x r := by
      ext y
      simp [mem_sphere, edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg hr]
    have hlevel : μ {y | edist y x = ENNReal.ofReal r} = 0 := by
      rwa [hlevel_eq]
    simpa only [eball_ofReal] using μ.continuousAt_measure_eball_of_measure_sphere_eq_zero x
      hrR (by simpa only [eball_ofReal] using hR) hlevel
  · have heq : (fun q : ℝ ↦ μ (ball x q)) =ᶠ[𝓝 r] (fun _ ↦ (0 : ℝ≥0∞)) := by
      filter_upwards [gt_mem_nhds hr] with q hq
      rw [ball_eq_empty.mpr hq.le, measure_empty]
    rw [ContinuousAt, ball_eq_empty.mpr hr.le, measure_empty]
    exact tendsto_const_nhds.congr' heq.symm

/-- For a finite measure with null spheres about `x`, the measure of the open ball
`B(x, r)` is continuous in `r`. -/
theorem continuous_measure_ball_of_measure_sphere_eq_zero
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (x : X) (h : ∀ r, μ (sphere x r) = 0) :
    Continuous fun r : ℝ ↦ μ (ball x r) :=
  continuous_iff_continuousAt.2 fun r ↦ μ.continuousAt_measure_ball_of_measure_sphere_eq_zero x
    (lt_add_one r) (measure_ne_top μ _) (h r)

end MeasureTheory.Measure
