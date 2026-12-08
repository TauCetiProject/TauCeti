/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Moments on metric balls and centered intervals

This file collects moment bounds on normed additive groups and radial minimization inequalities
for lower Lebesgue integrals on metric balls and centered intervals of the real line.

* `TauCeti.measure_ne_top_of_lintegral_norm_pow_ne_top`: a finite `n`-th moment forces finite
  measure for any locally finite measure on a seminormed additive group.
* `TauCeti.lintegral_norm_pow_le_mul_of_subset_closedBall` and
  `TauCeti.lintegral_norm_pow_le_add_of_sdiff_subset_closedBall`: bounding the `n`-th moment on
  subsets of `closedBall 0 R` by `R ^ n` times the measure (and via set differences).
* `TauCeti.setLIntegral_ball_le` and `TauCeti.setLIntegral_ball_eq_iff`: balls minimize monotone
  radial weights among sets of at least the same finite measure, uniquely up to null sets for
  strictly monotone weights.
* `TauCeti.lintegral_eball_le`, `TauCeti.lintegral_eball_eq_iff`,
  `TauCeti.lintegral_eball_add_sq_le`, and `TauCeti.lintegral_eball_add_sq_eq_iff`: on `ℝ` with
  Lebesgue measure, the centered interval `Metric.eball 0 (volume s / 2)` minimizes every monotone
  even weight `φ |t|` (including `a + t ^ 2`), uniquely up to null sets when `volume s ≠ ∞` and
  the weight is strictly increasing on `[0, ∞)`.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-! ### Moment bounds on normed groups -/

section NormedGroup

variable {E : Type*} [SeminormedAddGroup E] [MeasurableSpace E] {μ : Measure E}

/-- A finite `n`-th moment forces finite measure for any locally finite measure on a seminormed
additive group: outside a finite-measure ball around `0`, `‖x‖ ^ n` is bounded below by a positive
constant. -/
theorem measure_ne_top_of_lintegral_norm_pow_ne_top [IsLocallyFiniteMeasure μ] {s : Set E} {n : ℕ}
    (hmoment : (∫⁻ x in s, ENNReal.ofReal (‖x‖ ^ n) ∂μ) ≠ ∞) :
    μ s ≠ ∞ := by
  obtain ⟨r, hr, hball⟩ := (μ.finiteAt_nhds (0 : E)).exists_mem_basis Metric.nhds_basis_ball
  refine measure_ne_top_of_setLIntegral_ne_top hball.ne
    (ENNReal.ofReal_pos.2 (pow_pos hr n)).ne' ?_ hmoment
  refine Filter.Eventually.of_forall fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
  have hle : r ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
  exact pow_le_pow_left₀ hr.le hle n

/-- On a subset of `closedBall 0 R`, the `n`-th moment is at most `R ^ n` times the measure. -/
theorem lintegral_norm_pow_le_mul_of_subset_closedBall {s : Set E} {R : ℝ} {n : ℕ}
    (hs : s ⊆ Metric.closedBall 0 R) :
    ∫⁻ x in s, ENNReal.ofReal (‖x‖ ^ n) ∂μ ≤ ENNReal.ofReal (R ^ n) * μ s := by
  calc ∫⁻ x in s, ENNReal.ofReal (‖x‖ ^ n) ∂μ ≤ ∫⁻ _ in s, ENNReal.ofReal (R ^ n) ∂μ :=
        setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal <|
          pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.1 (hs hx)) n
    _ = ENNReal.ofReal (R ^ n) * μ s := setLIntegral_const _ _

/-- If `s \ t ⊆ closedBall 0 R`, then the `n`-th moment on `s` exceeds that on `t` by at most
`R ^ n * μ (s \ t)`. -/
theorem lintegral_norm_pow_le_add_of_sdiff_subset_closedBall {s : Set E} (t : Set E) {R : ℝ}
    {n : ℕ} (hs : s \ t ⊆ Metric.closedBall 0 R) :
    ∫⁻ x in s, ENNReal.ofReal (‖x‖ ^ n) ∂μ ≤
      (∫⁻ x in t, ENNReal.ofReal (‖x‖ ^ n) ∂μ) + ENNReal.ofReal (R ^ n) * μ (s \ t) :=
  setLIntegral_le_add_mul_measure_sdiff t <| Filter.Eventually.of_forall fun x hx ↦
    ENNReal.ofReal_le_ofReal <| pow_le_pow_left₀ (norm_nonneg x)
      (mem_closedBall_zero_iff.1 (hs hx)) n

end NormedGroup

/-! ### Radial minimization on metric balls -/

section MetricBall

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] {μ : Measure E}

/-- A ball minimizes any radial weight `φ (dist x x₀)` monotone on `[0, ∞)` among sets of at least
the same finite measure. Neither `φ` nor `s` needs to be measurable. -/
theorem setLIntegral_ball_le {x₀ : E} {r : ℝ} {s : Set E}
    (hfin : μ (Metric.ball x₀ r) ≠ ∞) (hmass : μ (Metric.ball x₀ r) ≤ μ s)
    {φ : ℝ → ℝ≥0∞} (hφ : MonotoneOn φ (Ici 0)) :
    ∫⁻ x in Metric.ball x₀ r, φ (dist x x₀) ∂μ ≤ ∫⁻ x in s, φ (dist x x₀) ∂μ := by
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.2 hr]
  · exact setLIntegral_le_of_measure_le hfin hmass (c := φ r)
      (Filter.Eventually.of_forall fun x hx ↦ hφ dist_nonneg hr.le (Metric.mem_ball.1 hx).le)
      (Filter.Eventually.of_forall fun x hx ↦
        hφ hr.le dist_nonneg (not_lt.1 (Metric.mem_ball.not.1 hx)))

/-- Equality in `setLIntegral_ball_le` for a strictly monotone radial weight on `[0, ∞)` and a
null-measurable set of equal finite measure characterizes the ball up to null sets. -/
theorem setLIntegral_ball_eq_iff [OpensMeasurableSpace E] {x₀ : E} {r : ℝ} {s : Set E}
    (hs : NullMeasurableSet s μ) (hfin : μ (Metric.ball x₀ r) ≠ ∞)
    (hmass : μ (Metric.ball x₀ r) = μ s)
    {φ : ℝ → ℝ≥0∞} (hφ : StrictMonoOn φ (Ici 0)) :
    (∫⁻ x in Metric.ball x₀ r, φ (dist x x₀) ∂μ) = (∫⁻ x in s, φ (dist x x₀) ∂μ) ↔
      s =ᵐ[μ] Metric.ball x₀ r := by
  rcases le_or_gt r 0 with hr | hr
  · have hball : Metric.ball x₀ r = ∅ := Metric.ball_eq_empty.2 hr
    have hs0 : μ s = 0 := by rwa [hball, measure_empty, eq_comm] at hmass
    simp [hball, setLIntegral_measure_zero _ _ hs0, ae_eq_empty.2 hs0]
  · have hr1 : 0 ≤ r + 1 := by linarith
    have hφr : φ r ≠ ∞ := ne_top_of_lt ((hφ hr.le hr1 (lt_add_one r)).trans_le le_top)
    have hIfin : (∫⁻ x in Metric.ball x₀ r, φ (dist x x₀) ∂μ) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top hφr hfin) <|
        (setLIntegral_mono measurable_const fun x hx ↦
          (hφ dist_nonneg hr.le (Metric.mem_ball.1 hx)).le).trans_eq (setLIntegral_const _ _)
    exact setLIntegral_eq_iff_of_measure_eq Metric.isOpen_ball.measurableSet.nullMeasurableSet hs
      hfin hmass hIfin
      (Filter.Eventually.of_forall fun x hx ↦ hφ dist_nonneg hr.le (Metric.mem_ball.1 hx))
      (Filter.Eventually.of_forall fun x hx ↦
        hφ.monotoneOn hr.le dist_nonneg (not_lt.1 (Metric.mem_ball.not.1 hx)))

end MetricBall

/-! ### Centered intervals on the real line -/

/-- Centering any subset of the real line decreases the lower Lebesgue integral of any even radial
weight `φ |t|` monotone on `[0, ∞)`. Neither `s` nor `φ` needs to be measurable, and `volume s`
may be infinite. -/
theorem lintegral_eball_le {φ : ℝ → ℝ≥0∞} (hφ : MonotoneOn φ (Ici 0)) (s : Set ℝ) :
    (∫⁻ t in Metric.eball (0 : ℝ) (volume s / 2), φ |t|) ≤ ∫⁻ t in s, φ |t| := by
  by_cases hfin : volume s = ∞
  · by_cases hzero : ∀ r : ℝ, 0 ≤ r → φ r = 0
    · simp [fun t : ℝ ↦ hzero |t| (abs_nonneg t)]
    · push Not at hzero
      obtain ⟨r, hr, hφr⟩ := hzero
      have htop : (∫⁻ t in s, φ |t|) = ∞ := by
        by_contra h
        refine measure_ne_top_of_setLIntegral_ne_top
          (t := Metric.closedBall (0 : ℝ) r) Metric.isBounded_closedBall.measure_lt_top.ne hφr ?_
          h hfin
        refine Filter.Eventually.of_forall fun t ht ↦ hφ hr (abs_nonneg t) ?_
        have : r < |t| := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
        exact this.le
      exact htop ▸ le_top
  · have hball :
        Metric.eball (0 : ℝ) (volume s / 2) = Metric.ball (0 : ℝ) (volume s / 2).toReal := by
      rw [← Metric.eball_ofReal, ENNReal.ofReal_toReal (ENNReal.div_ne_top hfin (by norm_num))]
    have hmass : volume (Metric.ball (0 : ℝ) (volume s / 2).toReal) = volume s := by
      rw [← hball, Real.volume_eball, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    rw [hball]
    simpa only [dist_zero_right, Real.norm_eq_abs] using
      setLIntegral_ball_le (μ := volume) (hmass.trans_ne hfin) hmass.le hφ

/-- Equality in `lintegral_eball_le` for a strictly monotone weight on `[0, ∞)` and a
null-measurable set of finite length characterizes the centered interval up to Lebesgue-null
sets. -/
theorem lintegral_eball_eq_iff {φ : ℝ → ℝ≥0∞} (hφ : StrictMonoOn φ (Ici 0))
    {s : Set ℝ} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞) :
    (∫⁻ t in Metric.eball (0 : ℝ) (volume s / 2), φ |t|) = (∫⁻ t in s, φ |t|) ↔
      s =ᵐ[volume] Metric.eball (0 : ℝ) (volume s / 2) := by
  have hball :
      Metric.eball (0 : ℝ) (volume s / 2) = Metric.ball (0 : ℝ) (volume s / 2).toReal := by
    rw [← Metric.eball_ofReal, ENNReal.ofReal_toReal (ENNReal.div_ne_top hfin (by norm_num))]
  have hmass : volume (Metric.ball (0 : ℝ) (volume s / 2).toReal) = volume s := by
    rw [← hball, Real.volume_eball, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  rw [hball]
  simpa only [dist_zero_right, Real.norm_eq_abs] using
    setLIntegral_ball_eq_iff (μ := volume) hs (hmass.trans_ne hfin) hmass hφ

/-- Centering any subset of the real line decreases its shifted quadratic moment
`∫⁻ t in s, ENNReal.ofReal (a + t ^ 2)`, allowing arbitrary `a : ℝ`, non-measurable `s`, infinite
length, and an infinite moment. -/
theorem lintegral_eball_add_sq_le (s : Set ℝ) (a : ℝ) :
    (∫⁻ t in Metric.eball (0 : ℝ) (volume s / 2), ENNReal.ofReal (a + t ^ 2)) ≤
      ∫⁻ t in s, ENNReal.ofReal (a + t ^ 2) := by
  have hmono : MonotoneOn (fun r : ℝ ↦ ENNReal.ofReal (a + r ^ 2)) (Ici 0) :=
    fun x hx y _ hxy ↦ ENNReal.ofReal_le_ofReal (by gcongr)
  simpa only [sq_abs] using lintegral_eball_le hmono s

/-- Equality in the centered-interval quadratic-moment comparison characterizes the centered
interval up to Lebesgue-null sets, assuming only `0 ≤ a` and finite length `volume s ≠ ∞`. -/
theorem lintegral_eball_add_sq_eq_iff {s : Set ℝ} (hs : NullMeasurableSet s volume)
    (hfin : volume s ≠ ∞) (a : ℝ) (ha : 0 ≤ a) :
    (∫⁻ t in Metric.eball (0 : ℝ) (volume s / 2), ENNReal.ofReal (a + t ^ 2)) =
      (∫⁻ t in s, ENNReal.ofReal (a + t ^ 2)) ↔
        s =ᵐ[volume] Metric.eball (0 : ℝ) (volume s / 2) := by
  have hstrict : StrictMonoOn (fun r : ℝ ↦ ENNReal.ofReal (a + r ^ 2)) (Ici 0) := by
    intro x (hx : 0 ≤ x) y _ hxy
    have hy : 0 < y := hx.trans_lt hxy
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith)
  simpa only [sq_abs] using lintegral_eball_eq_iff hstrict hs hfin

end TauCeti
