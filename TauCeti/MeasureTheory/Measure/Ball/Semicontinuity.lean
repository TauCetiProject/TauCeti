/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import TauCeti.Topology.Semicontinuity.Basic

/-!
# Semicontinuity of the measure of a ball in its centre

On an extended metric space, the measure of the open ball `B_r(x)` is the supremum of the measures
of the concentric balls of smaller radius (`MeasureTheory.Measure.measure_eball_eq_iSup_lt`). Hence
it is a lower semicontinuous function of its centre `x`, for every measure
(`MeasureTheory.Measure.lowerSemicontinuous_measure_eball`). Dually, the measure of a closed ball
`closedBall x r` is upper semicontinuous at `x` as soon as some larger concentric ball has finite
measure: the closed balls `closedBall x R` decrease to `closedBall x r` as `R → r⁺`, and
`closedBall y r ⊆ closedBall x R` for `y` close to `x`.

By lower semicontinuity, a bound `ν (ball x r) ≤ g r x` by upper semicontinuous functions `g r`,
required for all radii `r` in a fixed set, holds on a closed set of centres `x`
(`MeasureTheory.Measure.isClosed_setOf_forall_measure_ball_le`). By upper semicontinuity, this
applies to `g r x = μ (closedBall x r)` for a measure `μ` finite on compact sets of a proper space.

## Main results

* `MeasureTheory.Measure.measure_eball_eq_iSup_lt`: the measure of an open ball is the supremum of
  the measures of the concentric balls of smaller radius.
* `MeasureTheory.Measure.lowerSemicontinuous_measure_eball`: for every measure on an extended
  metric space, the measure of an open ball is a lower semicontinuous function of its centre.
* `IsCompact.exists_pos_forall_le_measure_eball`: the open balls of a fixed positive radius centred
  in a compact set have measure bounded below by a positive constant, for a measure that charges
  every nonempty open set.
* `MeasureTheory.Measure.isClosed_setOf_forall_measure_ball_le`: the centres at which the measures
  of open balls are bounded by upper semicontinuous functions of the centre form a closed set.
* `MeasureTheory.Measure.upperSemicontinuousAt_measure_closedBall`: the measure of a closed ball is
  upper semicontinuous in the centre at a point about which some larger closed ball has finite
  measure.
* `MeasureTheory.Measure.upperSemicontinuous_measure_closedBall`: the measure of a closed ball is
  upper semicontinuous in the centre on a proper space, for a measure finite on compact sets.
-/

public section

namespace MeasureTheory.Measure

open Metric Filter Set
open scoped ENNReal Topology

section PseudoEMetricSpace

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

/-- An open ball is exhausted by the concentric balls of smaller radius, so its measure is the
supremum of their measures. -/
theorem measure_eball_eq_iSup_lt (μ : Measure X) (x : X) (r : ℝ≥0∞) :
    μ (eball x r) = ⨆ r' < r, μ (eball x r') := by
  refine le_antisymm ?_ (iSup₂_le fun r' hr' ↦ measure_mono (eball_subset_eball hr'.le))
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  -- The ball `B_r(x)` is the increasing union of balls `B_{u n}(x)` with `u n ↑ r`.
  obtain ⟨u, hu_mono, hu_mem, hu_lim⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.2 hr)
  have hunion : eball x r = ⋃ n, eball x (u n) :=
    (iUnion_subset fun n ↦ eball_subset_eball (hu_mem n).2.le).antisymm' fun y hy ↦
      mem_iUnion.2 (hu_lim.eventually (lt_mem_nhds (mem_eball.1 hy))).exists
  have hmono : Monotone fun n ↦ eball x (u n) := fun m n hmn ↦
    eball_subset_eball (hu_mono.monotone hmn)
  rw [hunion, hmono.measure_iUnion]
  exact iSup_le fun n ↦ le_iSup₂_of_le (u n) (hu_mem n).2 le_rfl

/-- For every measure on an extended metric space, the measure of the open ball `B_r(x)` is a
lower semicontinuous function of its centre `x`. -/
theorem lowerSemicontinuous_measure_eball (μ : Measure X) (r : ℝ≥0∞) :
    LowerSemicontinuous fun x ↦ μ (eball x r) := by
  intro x a ha
  beta_reduce at ha ⊢
  rw [measure_eball_eq_iSup_lt] at ha
  obtain ⟨r', hr'⟩ := lt_iSup_iff.1 ha
  obtain ⟨hr', hn⟩ := lt_iSup_iff.1 hr'
  -- Points `y` with `edist x y < r - r'` have `B_{r'}(x) ⊆ B_r(y)`.
  have hpos : 0 < r - r' := tsub_pos_of_lt hr'
  filter_upwards [eball_mem_nhds x hpos] with y hy
  have hxy : edist x y < r - r' := mem_eball'.1 hy
  refine hn.trans_le (measure_mono (eball_subset ?_ hxy.ne_top))
  calc edist x y + r' ≤ (r - r') + r' := by gcongr
    _ = r := tsub_add_cancel_of_le hr'.le

/-- If a measure charges every nonempty open set, then the open balls of a fixed positive radius
with centres in a compact set have measure at least some positive constant. -/
theorem _root_.IsCompact.exists_pos_forall_le_measure_eball {K : Set X} (hK : IsCompact K)
    (μ : Measure X) [μ.IsOpenPosMeasure] {r : ℝ≥0∞} (hr : r ≠ 0) :
    ∃ m > 0, ∀ x ∈ K, m ≤ μ (eball x r) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨x, -, hx⟩ := ((lowerSemicontinuous_measure_eball μ r).lowerSemicontinuousOn K
    ).exists_isMinOn hne hK
  exact ⟨μ (eball x r), isOpen_eball.measure_pos μ ⟨x, mem_eball_self hr.bot_lt⟩, hx⟩

end PseudoEMetricSpace

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- If each `g r`, for `r ∈ I`, is upper semicontinuous, then the centres `x` such that
`ν (ball x r) ≤ g r x` for every `r ∈ I` form a closed set. -/
theorem isClosed_setOf_forall_measure_ball_le (ν : Measure X) {I : Set ℝ} {g : ℝ → X → ℝ≥0∞}
    (hg : ∀ r ∈ I, UpperSemicontinuous (g r)) :
    IsClosed {x | ∀ r ∈ I, ν (ball x r) ≤ g r x} := by
  simp only [ofPred_forall]
  refine isClosed_biInter fun r hr ↦ isOpen_compl_iff.1 ?_
  have hν : LowerSemicontinuous fun x ↦ ν (ball x r) := by
    simpa only [eball_ofReal] using lowerSemicontinuous_measure_eball ν (ENNReal.ofReal r)
  simpa only [compl_ofPred, not_le] using (hg r hr).isOpen_lt hν

variable [OpensMeasurableSpace X] {μ : Measure X}

/-- The measure of the closed ball `closedBall x r` is upper semicontinuous in its centre `x`, at
every point about which some closed ball of larger radius has finite measure. -/
theorem upperSemicontinuousAt_measure_closedBall {x : X} {r R : ℝ} (hrR : r < R)
    (hR : μ (closedBall x R) ≠ ∞) : UpperSemicontinuousAt (fun y ↦ μ (closedBall y r)) x := by
  intro a ha
  have hlim : Tendsto (fun R ↦ μ (closedBall x R)) (𝓝[>] r) (𝓝 (μ (closedBall x r))) := by
    rw [← biInter_gt_closedBall x r]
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

end PseudoMetricSpace

end MeasureTheory.Measure
