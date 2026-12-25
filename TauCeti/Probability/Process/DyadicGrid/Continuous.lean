/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import TauCeti.Topology.Instances.Real.DyadicGrid
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Continuous real processes sampled on dyadic grids

Let `X` be a real process with continuous paths, indexed by `ℝ≥0`, and let `[0, t]` be a finite
interval with its dyadic grids `TauCeti.dyadicTime t n`. By uniform continuity on compact intervals,
the probability that `X` oscillates by at least `δ > 0` between two consecutive points of the grid
of level `n` vanishes as the mesh refines. The event that `X` exceeds a level somewhere on `[0, t]`
is the countable union of the events that it does so at a point of one of the grids; in particular,
it is measurable.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Chapter 1, §§2 and 5.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace TauCeti

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

/-- On a finite measure space, the measure of outcomes where an almost-surely continuous process
with almost everywhere measurable fixed-time evaluations oscillates by at least `δ > 0` across
consecutive points of the level-`n` dyadic grid on `[0, t]` tends to `0` as `n → ∞`. -/
theorem tendsto_measure_exists_abs_sub_dyadicTime_ge {m : MeasurableSpace Ω} (P : Measure Ω)
    [IsFiniteMeasure P] (hX : ∀ s, AEMeasurable (X s) P) (hc : ∀ᵐ ω ∂P, Continuous (X · ω))
    (t : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun n : ℕ ↦ P {ω | ∃ k : Fin (2 ^ n),
      δ ≤ |X (dyadicTime t n k.succ) ω - X (dyadicTime t n k.castSucc) ω|}) atTop
      (𝓝 0) := by
  let Y (s : ℝ≥0) : Ω → ℝ := (hX s).mk (X s)
  let OscY (n : ℕ) : Set Ω := {ω | ∃ k : Fin (2 ^ n),
    δ ≤ |Y (dyadicTime t n k.succ) ω - Y (dyadicTime t n k.castSucc) ω|}
  have hm (n : ℕ) : MeasurableSet (OscY n) := by
    simpa only [OscY, Y, ofPred_exists, Function.comp_apply, Pi.sub_apply] using .iUnion fun _ ↦
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp ((hX _).measurable_mk.sub (hX _).measurable_mk))
  have hXY (n : ℕ) : ∀ᵐ ω ∂P, ∀ j : Fin (2 ^ n + 1),
      X (dyadicTime t n j) ω = Y (dyadicTime t n j) ω :=
    ae_all_iff.mpr fun j ↦ (hX (dyadicTime t n j)).ae_eq_mk
  have he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ OscY n ↔ ω ∈ (∅ : Set Ω) := by
    filter_upwards [hc, ae_all_iff.mpr hXY] with ω hcont hω
    obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hcont.continuousOn) δ hδ
    filter_upwards [(tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      : Tendsto (fun n : ℕ ↦ (t : ℝ) / 2 ^ n) atTop (𝓝 0)).eventually (gt_mem_nhds hη)] with n hn
    simp only [OscY, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
    intro k hk; rw [← hω n k.succ, ← hω n k.castSucc] at hk; refine hk.not_gt ?_
    simpa only [Real.dist_eq] using hmod _ ⟨bot_le, dyadicTime_le t n _⟩
      _ ⟨bot_le, dyadicTime_le t n _⟩ ((dist_dyadicTime_succ t n k).trans_lt hn)
  rw [← measure_empty (μ := P)]
  refine (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop .empty hm he).congr
    fun n ↦ measure_congr (eventuallyEqSet_iff.mpr
      ((hXY n).mono fun _ hω ↦ exists_congr fun k ↦ by rw [← hω k.succ, ← hω k.castSucc]))

/-- For an everywhere-continuous real process, exceeding `b` somewhere on `[0, t]` is equivalent
to exceeding `b` at a point of some level-`n` dyadic grid on `[0, t]`. -/
theorem setOf_exists_le_gt_eq_iUnion_dyadicTime (hc : ∀ ω, Continuous (X · ω)) (t : ℝ≥0)
    (b : ℝ) : {ω | ∃ s ≤ t, b < X s ω} =
      ⋃ n : ℕ, {ω | ∃ k : Fin (2 ^ n + 1), b < X (dyadicTime t n k) ω} := by
  ext ω; simp only [mem_iUnion, mem_ofPred_eq]; exact ⟨fun ⟨s, hst, hs⟩ ↦
      exists_dyadicTime_mem_open hst (isOpen_lt continuous_const (hc ω)) hs,
    fun ⟨n, k, hk⟩ ↦ ⟨dyadicTime t n k, dyadicTime_le t n k, hk⟩⟩

/-- For an everywhere-continuous real process with measurable fixed-time evaluations, the event of
exceeding `b` somewhere on `[0, t]` is measurable. -/
theorem measurableSet_exists_le_gt {m : MeasurableSpace Ω} (hX : ∀ s, Measurable (X s))
    (hc : ∀ ω, Continuous (X · ω)) (t : ℝ≥0) (b : ℝ) : MeasurableSet {ω | ∃ s ≤ t, b < X s ω} := by
  rw [setOf_exists_le_gt_eq_iUnion_dyadicTime hc t b]
  refine .iUnion fun _ ↦ ?_; rw [ofPred_exists]
  exact .iUnion fun _ ↦ measurableSet_lt measurable_const (hX _)

end TauCeti
