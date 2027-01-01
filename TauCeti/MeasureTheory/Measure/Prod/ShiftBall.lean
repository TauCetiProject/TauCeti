/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Group.Action.Fiber

/-!
# Product measure of a family of translated balls

Every section in the real variable is a ball of the same radius. Its length is independent
of the measurable translation parameter.

On a second-countable seminormed group with a translation-invariant measure `ν`, integrating the
`ρ`-mass of `ball c r` over the centre `c` gives `ν (ball 0 r)` times the total mass of `ρ`, for
every measure `ρ` (`MeasureTheory.lintegral_measure_ball`). For s-finite measures the same holds for
closed balls (`MeasureTheory.lintegral_measure_closedBall`).
-/

public section

open Set
open scoped ENNReal Pointwise

namespace MeasureTheory

/-- The product measure of a family of real balls with a measurable shift is the common
length times the total measure of the parameter space. -/
theorem volume_prod_setOf_abs_add_sub_lt {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {f : X → ℝ} (hf : Measurable f) (a r : ℝ) :
    (volume.prod μ) {p : ℝ × X | |f p.2 + p.1 - a| < r} =
      ENNReal.ofReal (2 * r) * μ univ := by
  have hm : MeasurableSet {p : ℝ × X | |f p.2 + p.1 - a| < r} :=
    measurableSet_lt (continuous_abs.measurable.comp
      (((hf.comp measurable_snd).add measurable_fst).sub measurable_const)) measurable_const
  rw [Measure.prod_apply_symm hm]
  have he (x : X) : (fun t ↦ (t, x)) ⁻¹' {p : ℝ × X | |f p.2 + p.1 - a| < r} =
      Metric.ball (a - f x) r := by
    ext t
    simp only [mem_preimage, mem_ofPred_eq, Metric.mem_ball, Real.dist_eq]
    rw [sub_sub_eq_add_sub, add_comm t]
  simp_rw [he, Real.volume_ball]
  rw [lintegral_const]

section Average

variable {E : Type*} [SeminormedAddGroup E] [SecondCountableTopology E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [MeasurableAdd E] (ν ρ : Measure E) [ν.IsAddLeftInvariant]

omit [SecondCountableTopology E] [OpensMeasurableSpace E] in
/-- Tonelli's theorem for the relation `-x + c ∈ S`, which for a ball `S` about `0` bounds the
distance from `x` to `c`. Let `ν` and `ρ` be s-finite and `ν` translation invariant, and let `S` and
the set of pairs `(x, c)` with `-x + c ∈ S` be measurable. Then the masses `ρ {x | -x + c ∈ S}`
integrate over `c` against `ν` to `ν S * ρ univ`. -/
private theorem lintegral_measure_setOf_neg_add_mem [SFinite ν] [SFinite ρ] {S : Set E}
    (hS : MeasurableSet S) (hS' : MeasurableSet {p : E × E | -p.1 + p.2 ∈ S}) :
    ∫⁻ c, ρ {x | -x + c ∈ S} ∂ν = ν S * ρ univ := by
  simpa using lintegral_measure_vadd_mem ρ (f := fun x : E ↦ -x) univ hS'.nullMeasurableSet
    (.of_forall fun x ↦ measurePreserving_add_left ν (-x)) hS.nullMeasurableSet

/-- **Averaging the mass of closed balls over their centre.** Let `ν` be an s-finite
translation-invariant measure on a second-countable seminormed group, for instance a Haar measure on
a finite-dimensional real normed space, and `ρ` an s-finite measure. The `ρ`-masses of the balls
`closedBall c r`, integrated over the centre `c` against `ν`, give the `ν`-mass of `closedBall 0 r`
times the total mass of `ρ`. Unlike for open balls (`MeasureTheory.lintegral_measure_ball`), neither
s-finiteness hypothesis can be dropped: on `ℝ` with `r = 0` the identity fails when one measure is
Lebesgue measure and the other is the counting measure. -/
theorem lintegral_measure_closedBall [SFinite ν] [SFinite ρ] (r : ℝ) :
    ∫⁻ c, ρ (Metric.closedBall c r) ∂ν = ν (Metric.closedBall 0 r) * ρ univ := by
  have hS : IsClosed (Metric.closedBall (0 : E) r) := Metric.isClosed_closedBall
  rw [← lintegral_measure_setOf_neg_add_mem ν ρ hS.measurableSet (by
    simpa only [mem_closedBall_zero_iff, ← dist_eq_norm_neg_add] using
      (isClosed_le continuous_dist continuous_const).measurableSet)]
  simp [Metric.closedBall, dist_eq_norm_neg_add]

/-- **Averaging the mass of balls over their centre.** Let `ν` be a translation-invariant measure on
a second-countable seminormed group, for instance a Haar measure on a finite-dimensional real normed
space, and `ρ` any measure. The `ρ`-masses of the balls `ball c r`, integrated over the centre `c`
against `ν`, give the `ν`-mass of `ball 0 r` times the total mass of `ρ`. Unlike for closed balls
(`MeasureTheory.lintegral_measure_closedBall`), neither measure needs to be s-finite. -/
theorem lintegral_measure_ball (r : ℝ) :
    ∫⁻ c, ρ (Metric.ball c r) ∂ν = ν (Metric.ball 0 r) * ρ univ := by
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.2 hr]
  have hr' : 0 < r / 2 := half_pos hr
  have hν (x : E) : ν (Metric.ball x (r / 2)) = ν (Metric.ball 0 (r / 2)) := by
    rw [← measure_preimage_add ν x, Metric.preimage_add_left_ball, neg_add_cancel]
  -- A measure for which all balls of radius `r / 2` are null is zero.
  have hzero (κ : Measure E) (h : ∀ x, κ (Metric.ball x (r / 2)) = 0) : κ = 0 :=
    Measure.measure_univ_eq_zero.1 (measure_null_of_locally_null _ fun x _ ↦
      ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr'), h x⟩)
  by_cases hfin : ν (Metric.ball 0 (r / 2)) ≠ ∞ ∧ ∀ x, ρ (Metric.ball x (r / 2)) ≠ ∞
  · -- Both measures are locally finite, hence σ-finite, and Tonelli's theorem applies.
    have : IsLocallyFiniteMeasure ν :=
      ⟨fun x ↦ ⟨_, Metric.ball_mem_nhds x hr', (hν x).trans_lt hfin.1.lt_top⟩⟩
    have : IsLocallyFiniteMeasure ρ :=
      ⟨fun x ↦ ⟨_, Metric.ball_mem_nhds x hr', (hfin.2 x).lt_top⟩⟩
    have hS : IsOpen (Metric.ball (0 : E) r) := Metric.isOpen_ball
    rw [← lintegral_measure_setOf_neg_add_mem ν ρ hS.measurableSet (by
      simpa only [mem_ball_zero_iff, ← dist_eq_norm_neg_add] using
        (isOpen_lt continuous_dist continuous_const).measurableSet)]
    simp [Metric.ball, dist_eq_norm_neg_add]
  rcases eq_or_ne ν 0 with rfl | hν0
  · simp
  rcases eq_or_ne ρ 0 with rfl | hρ0
  · simp
  -- Otherwise some ball `B` of radius `r / 2` has `ν B * ρ B = ∞`. It lies in `ball c r` for each
  -- of its points `c`, so both sides are infinite.
  obtain ⟨x, hx⟩ : ∃ x, ν (Metric.ball 0 (r / 2)) * ρ (Metric.ball x (r / 2)) = ∞ := by
    by_cases hν' : ν (Metric.ball 0 (r / 2)) = ∞
    · obtain ⟨x, hx⟩ := not_forall.1 (mt (hzero ρ) hρ0)
      exact ⟨x, by rw [hν', ENNReal.top_mul hx]⟩
    · obtain ⟨x, hx⟩ := not_forall_not.1 (not_and.1 hfin hν')
      exact ⟨x, by rw [hx, ENNReal.mul_top fun h ↦ hν0 (hzero ν fun y ↦ (hν y).trans h)]⟩
  trans ∞
  · refine top_le_iff.1 (le_trans ?_ (setLIntegral_le_lintegral (Metric.ball x (r / 2)) _))
    rw [← hx, ← hν x, mul_comm, ← setLIntegral_const]
    refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun c hc ↦
      measure_mono (Metric.ball_subset_ball' ?_)
    linarith [Metric.mem_ball'.1 hc]
  · refine (top_le_iff.1 (hx.ge.trans ?_)).symm
    gcongr
    · linarith
    · exact subset_univ _

end Average

end MeasureTheory
