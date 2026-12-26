/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import TauCeti.MeasureTheory.Measure.InterBall

/-!
# Semicontinuity of the measure of a closed ball in its centre

The measure of an open ball `ball x r` is a lower semicontinuous function of its centre `x`, for
every measure (`MeasureTheory.Measure.lowerSemicontinuous_measure_eball`). Dually, the measure of
a closed ball `closedBall x r` is upper semicontinuous at `x` as soon as some larger concentric
ball has finite measure: the closed balls `closedBall x R` decrease to `closedBall x r` as
`R → r⁺`, and `closedBall y r ⊆ closedBall x R` for `y` close to `x`.

Together, the two facts show that a comparison `ν (ball x r) ≤ μ (closedBall x r)` between two
measures, required for all radii `r` in a fixed set, holds on a closed set of centres `x`.

## Main results

* `MeasureTheory.Measure.upperSemicontinuousAt_measure_closedBall`: upper semicontinuity at a
  point about which some larger ball has finite measure.
* `MeasureTheory.Measure.upperSemicontinuous_measure_closedBall`: upper semicontinuity on a proper
  space, for a measure finite on compact sets.
* `MeasureTheory.Measure.isClosed_setOf_forall_measure_ball_le_measure_closedBall`: the closed set
  of centres at which the balls of one measure are dominated by the closed balls of another.
-/

public section

namespace MeasureTheory.Measure

open Metric Filter Set
open scoped ENNReal Topology

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X}

/-- The measure of the closed ball `closedBall x r` is upper semicontinuous in its centre `x`, at
every point about which some closed ball of larger radius has finite measure. -/
theorem upperSemicontinuousAt_measure_closedBall {x : X} {r R : ℝ} (hrR : r < R)
    (hR : μ (closedBall x R) ≠ ∞) : UpperSemicontinuousAt (fun y ↦ μ (closedBall y r)) x := by
  intro a ha
  have hlim : Tendsto (fun R ↦ μ (closedBall x R)) (𝓝[>] r) (𝓝 (μ (closedBall x r))) := by
    have hinter : closedBall x r = ⋂ R > r, closedBall x R := by
      ext y
      simp only [mem_closedBall, mem_iInter]
      exact ⟨fun h R hR ↦ h.trans hR.le, fun h ↦ le_of_forall_gt_imp_ge_of_dense h⟩
    rw [hinter]
    exact tendsto_measure_biInter_gt (fun _ _ ↦ measurableSet_closedBall.nullMeasurableSet)
      (fun _ _ _ h ↦ closedBall_subset_closedBall h) ⟨R, hrR, hR⟩
  -- Choose a slightly larger concentric ball whose measure is still less than `a`.
  obtain ⟨R', hR'a, hR'⟩ := ((hlim.eventually (gt_mem_nhds ha)).and self_mem_nhdsWithin).exists
  filter_upwards [ball_mem_nhds x (sub_pos.2 hR')] with y hy
  refine (measure_mono (closedBall_subset_closedBall' ?_)).trans_lt hR'a
  linarith [mem_ball.1 hy]

variable [ProperSpace X] [IsFiniteMeasureOnCompacts μ]

variable (μ) in
/-- On a proper space, for a measure finite on compact sets, the measure of the closed ball
`closedBall x r` is an upper semicontinuous function of its centre `x`. -/
theorem upperSemicontinuous_measure_closedBall (r : ℝ) :
    UpperSemicontinuous fun x ↦ μ (closedBall x r) := fun _ ↦
  upperSemicontinuousAt_measure_closedBall (lt_add_one r) measure_closedBall_lt_top.ne

/-- The centres `x` such that the open balls `ball x r`, with `r` in a given set of radii, have
`ν`-measure at most the `μ`-measure of `closedBall x r` form a closed set. The measure `ν` is
arbitrary; `μ` is finite on compact sets of a proper space. -/
theorem isClosed_setOf_forall_measure_ball_le_measure_closedBall (ν : Measure X) (I : Set ℝ) :
    IsClosed {x | ∀ r ∈ I, ν (ball x r) ≤ μ (closedBall x r)} := by
  simp only [ofPred_forall]
  refine isClosed_biInter fun r _ ↦ isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx ↦ ?_)
  rw [mem_compl_iff, mem_ofPred, not_le] at hx
  obtain ⟨c, hμc, hcν⟩ := exists_between hx
  have hν : ∀ᶠ y in 𝓝 x, c < ν (ball y r) := by
    simpa only [eball_ofReal] using lowerSemicontinuous_measure_eball ν (ENNReal.ofReal r) x c
      (by simpa only [eball_ofReal] using hcν)
  filter_upwards [hν, upperSemicontinuous_measure_closedBall μ r x c hμc] with y hy hy'
  exact not_le.2 (hy'.trans hy)

end MeasureTheory.Measure
