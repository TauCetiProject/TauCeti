/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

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
open scoped ENNReal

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

variable {E : Type*} [SeminormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] (ν ρ : Measure E) [ν.IsAddLeftInvariant]

/-- Tonelli's theorem for the masses of the sets `c - A`, with `A` measurable: a point `x` lies in
`c - A` exactly when `c` lies in `x + A`, which has the `ν`-mass of `A`. -/
private theorem lintegral_measure_preimage_const_sub [SFinite ν] [SFinite ρ] {A : Set E}
    (hA : MeasurableSet A) : ∫⁻ c, ρ ((c - ·) ⁻¹' A) ∂ν = ν A * ρ univ := by
  have hm : MeasurableSet {p : E × E | p.1 - p.2 ∈ A} := (measurable_fst.sub measurable_snd) hA
  have h := (Measure.prod_apply (μ := ν) (ν := ρ) hm).symm.trans (Measure.prod_apply_symm hm)
  refine h.trans ?_
  rw [← lintegral_const]
  refine lintegral_congr fun x ↦ ?_
  rw [← measure_preimage_add ν (-x) A]
  congr 1
  ext c
  simp [neg_add_eq_sub]

/-- **Averaging the mass of closed balls over their centre.** Let `ν` be a translation-invariant
measure on a second-countable seminormed group, for instance a Haar measure on a finite-dimensional
real normed space. The `ρ`-masses of the balls `closedBall c r`, integrated over the centre `c`
against `ν`, give the `ν`-mass of `closedBall 0 r` times the total mass of `ρ`. -/
theorem lintegral_measure_closedBall [SFinite ν] [SFinite ρ] (r : ℝ) :
    ∫⁻ c, ρ (Metric.closedBall c r) ∂ν = ν (Metric.closedBall 0 r) * ρ univ := by
  have h := lintegral_measure_preimage_const_sub ν ρ (Metric.isClosed_closedBall (x := (0 : E))
    (ε := r)).measurableSet
  have hc (c : E) : (c - ·) ⁻¹' Metric.closedBall 0 r = Metric.closedBall c r := by
    ext x
    rw [mem_preimage, mem_closedBall_zero_iff, ← dist_eq_norm, Metric.mem_closedBall']
  simpa only [hc] using h

/-- **Averaging the mass of balls over their centre.** Let `ν` be a translation-invariant measure on
a second-countable seminormed group, for instance a Haar measure on a finite-dimensional real normed
space. The `ρ`-masses of the balls `ball c r`, integrated over the centre `c` against `ν`, give the
`ν`-mass of `ball 0 r` times the total mass of `ρ`. Unlike for closed balls
(`MeasureTheory.lintegral_measure_closedBall`), neither measure needs to be s-finite. -/
theorem lintegral_measure_ball (r : ℝ) :
    ∫⁻ c, ρ (Metric.ball c r) ∂ν = ν (Metric.ball 0 r) * ρ univ := by
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.2 hr]
  have hr' : 0 < r / 2 := half_pos hr
  have hν (x : E) : ν (Metric.ball x (r / 2)) = ν (Metric.ball 0 (r / 2)) := by
    rw [← measure_preimage_add ν x, preimage_add_ball, sub_self]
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
    have h := lintegral_measure_preimage_const_sub ν ρ (Metric.isOpen_ball (x := (0 : E))
      (ε := r)).measurableSet
    have hc (c : E) : (c - ·) ⁻¹' Metric.ball 0 r = Metric.ball c r := by
      ext x
      rw [mem_preimage, mem_ball_zero_iff, ← dist_eq_norm, Metric.mem_ball']
    simpa only [hc] using h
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
