/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Moments and radial weights on metric balls

For a locally finite measure on a seminormed additive group, a finite moment of any natural
order forces finite measure (`TauCeti.measure_ne_top_of_lintegral_norm_pow_ne_top`).
On a closed ball of radius `R` about zero, the moment of order `n` is bounded by `R ^ n` times
the measure. To bound the increase from one set to another it suffices that the added part
lies in the ball (`TauCeti.lintegral_norm_pow_le_add_of_sdiff_subset_closedBall`).

In a pseudometric space, a ball of finite measure minimizes the integral of any increasing
radial weight among sets of at least that measure (`TauCeti.setLIntegral_ball_le`), and more
generally among the measures of at least that mass which the given measure dominates on the ball
(`TauCeti.setLIntegral_ball_le_lintegral_of_restrict_le`). For strictly increasing weights and
measurable open sets, a null-measurable competitor of equal measure attains the minimum exactly when
it agrees with the ball almost everywhere (`TauCeti.setLIntegral_ball_eq_iff`). For positive radius
`r`, the boundary value `φ r` serves as the threshold in the bathtub principle of Lieb and Loss
(*Analysis*, Theorem 1.14). Strict increase puts every point of the open ball strictly below that
threshold, even when the boundary sphere has positive measure.
-/

public section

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

/-- If `s \ t ⊆ closedBall 0 R`, then the `n`-th moment on `s` exceeds that on `t` by at most
`R ^ n * μ (s \ t)`. -/
theorem lintegral_norm_pow_le_add_of_sdiff_subset_closedBall {s : Set E} (t : Set E) {R : ℝ}
    {n : ℕ} (hs : s \ t ⊆ Metric.closedBall 0 R) :
    ∫⁻ x in s, ENNReal.ofReal (‖x‖ ^ n) ∂μ ≤
      (∫⁻ x in t, ENNReal.ofReal (‖x‖ ^ n) ∂μ) + ENNReal.ofReal (R ^ n) * μ (s \ t) :=
  setLIntegral_le_add_mul_measure_sdiff t <| Filter.Eventually.of_forall fun x hx ↦
    ENNReal.ofReal_le_ofReal <| pow_le_pow_left₀ (norm_nonneg x)
      (mem_closedBall_zero_iff.1 (hs hx)) n

/-- On a subset of `closedBall 0 R`, the `n`-th moment is at most `R ^ n` times the measure. -/
theorem lintegral_norm_pow_le_mul_of_subset_closedBall {s : Set E} {R : ℝ} {n : ℕ}
    (hs : s ⊆ Metric.closedBall 0 R) :
    ∫⁻ x in s, ENNReal.ofReal (‖x‖ ^ n) ∂μ ≤ ENNReal.ofReal (R ^ n) * μ s := by
  simpa using lintegral_norm_pow_le_add_of_sdiff_subset_closedBall (μ := μ) (s := s)
    (n := n) (R := R) ∅ (by simpa using hs)

end NormedGroup

/-! ### Radial minimization on metric balls -/

section MetricBall

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] {μ : Measure E}

/-- A ball of finite `ν`-measure minimizes the integral of `φ (dist x x₀)` among the measures `μ`
that are dominated by `ν` on the ball and have at least the mass `ν (ball x₀ r)`, when `φ` is
monotone on `[0, ∞)`. The function `φ` need not be measurable. -/
theorem setLIntegral_ball_le_lintegral_of_restrict_le {ν : Measure E} {x₀ : E} {r : ℝ}
    (hfin : ν (Metric.ball x₀ r) ≠ ∞)
    (hμν : μ.restrict (Metric.ball x₀ r) ≤ ν.restrict (Metric.ball x₀ r))
    (hmass : ν (Metric.ball x₀ r) ≤ μ univ) {φ : ℝ → ℝ≥0∞} (hφ : MonotoneOn φ (Ici 0)) :
    ∫⁻ x in Metric.ball x₀ r, φ (dist x x₀) ∂ν ≤ ∫⁻ x, φ (dist x x₀) ∂μ := by
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.2 hr]
  · exact setLIntegral_le_lintegral_of_restrict_le hfin hμν hmass (c := φ r)
      (Filter.Eventually.of_forall fun x hx ↦ hφ dist_nonneg hr.le (Metric.mem_ball.1 hx).le)
      (Filter.Eventually.of_forall fun x hx ↦
        hφ hr.le dist_nonneg (not_lt.1 (Metric.mem_ball.not.1 hx)))

/-- A ball of finite measure minimizes the integral of `φ (dist x x₀)` among sets of at least
that measure when `φ` is monotone on `[0, ∞)`. Neither `φ` nor `s` needs to be measurable. -/
theorem setLIntegral_ball_le {x₀ : E} {r : ℝ} {s : Set E}
    (hfin : μ (Metric.ball x₀ r) ≠ ∞) (hmass : μ (Metric.ball x₀ r) ≤ μ s)
    {φ : ℝ → ℝ≥0∞} (hφ : MonotoneOn φ (Ici 0)) :
    ∫⁻ x in Metric.ball x₀ r, φ (dist x x₀) ∂μ ≤ ∫⁻ x in s, φ (dist x x₀) ∂μ :=
  setLIntegral_ball_le_lintegral_of_restrict_le hfin
    (Measure.restrict_mono_measure Measure.restrict_le_self _) (by simpa using hmass) hφ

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
  · have hφr : φ r ≠ ∞ := ne_top_of_lt (hφ hr.le (by positivity : 0 ≤ r + 1) (lt_add_one r))
    have hIfin : (∫⁻ x in Metric.ball x₀ r, φ (dist x x₀) ∂μ) ≠ ∞ := by
      refine (setLIntegral_lt_top_of_le_nnreal hfin ⟨(φ r).toNNReal, fun x hx ↦ ?_⟩).ne
      rw [ENNReal.coe_toNNReal hφr]
      exact (hφ dist_nonneg hr.le (Metric.mem_ball.1 hx)).le
    exact setLIntegral_eq_iff_of_measure_eq Metric.isOpen_ball.measurableSet.nullMeasurableSet hs
      hfin hmass hIfin
      (Filter.Eventually.of_forall fun x hx ↦ hφ dist_nonneg hr.le (Metric.mem_ball.1 hx))
      (Filter.Eventually.of_forall fun x hx ↦
        hφ.monotoneOn hr.le dist_nonneg (not_lt.1 (Metric.mem_ball.not.1 hx)))

end MetricBall

end TauCeti
