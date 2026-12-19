/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Basic
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Analysis.SpecialFunctions.Integrals.Log.Power
import TauCeti.Analysis.SpecialFunctions.Integrals.PosLog
import TauCeti.MeasureTheory.Integral.Circle.Average
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.ConditionalProbability

/-!
# The logarithmic potential of the uniform law on a disc

Let `c : ℂ` and `r > 0`. The uniform probability measure on the disc of center `c` and radius `r`
has logarithmic potential `U(z) = ∫ log ‖z - w‖`, with respect to that measure, equal to

* `log ‖z - c‖` for `r ≤ ‖z - c‖`, the potential of the point mass at `c`;
* `log r + (‖z - c‖ ^ 2 / r ^ 2 - 1) / 2` for `‖z - c‖ < r`, a quadratic function of the
  distance to the center.

The kernel `w ↦ log ‖z - w‖` is integrable against the law at every point `z`, so these formulas
hold everywhere, not only for almost every `z`. For `c = 0` and `r = 1` the law is the circular law,
and these formulas are the limiting potential against which the potentials of random eigenvalue
distributions are compared to prove weak convergence to it.

## Main results

* `TauCeti.Probability.integrable_log_norm_sub_uniformBallMeasure`: the logarithmic kernel is
  integrable against the uniform law on a disc.
* `TauCeti.Probability.setIntegral_ball_log_norm_sub_eq_logarithmicPotential`: the integral of the
  logarithmic kernel over the disc is its area times the potential.
* `TauCeti.Probability.logarithmicPotential_uniformBallMeasure_of_le_norm_sub`: the potential
  outside the open disc.
* `TauCeti.Probability.logarithmicPotential_uniformBallMeasure_of_norm_sub_lt`: the potential
  inside the disc.
* `TauCeti.Probability.log_norm_sub_le_logarithmicPotential_uniformBallMeasure`: the potential is
  at least that of the point mass at the center, the sub-mean-value inequality for the logarithmic
  kernel.
* `TauCeti.Probability.laplacian_logarithmicPotential_uniformBallMeasure_of_norm_sub_lt` and
  `TauCeti.Probability.harmonicAt_logarithmicPotential_uniformBallMeasure_of_lt_norm_sub`: inside
  the disc the Laplacian of the potential is `2 / r ^ 2`, which is `2π` times the density
  `(π r ^ 2)⁻¹` of the law, and off the closed disc the potential is harmonic.

## Implementation notes

The computation uses polar coordinates about `c`. By Jensen's formula, the average of
`log ‖z - w‖` over the circle of radius `ρ` about `c` is `log (max ρ ‖z - c‖)`; this is
`TauCeti.circleAverage_log_norm_sub_const_eq_log_max`, a form of Mathlib's
`circleAverage_log_norm_sub_const_eq_log_radius_add_posLog`. What remains is the radial integral
`2 / r ^ 2 * ∫ ρ in 0..r, ρ * log (max ρ ‖z - c‖)`.

## References

* C. Bordenave, D. Chafaï, *Around the circular law*, Probab. Surveys 9 (2012), §4.1, (4.2),
  where the potential is defined with the opposite sign.
-/

public section

noncomputable section

open MeasureTheory Metric Set Real
open scoped ENNReal

namespace TauCeti.Probability

/-- For every `z : ℂ`, the logarithmic kernel `w ↦ log ‖z - w‖` is integrable against the uniform
law on a disc of any radius, so the logarithmic potential of the law is a genuine integral at every
point. -/
theorem integrable_log_norm_sub_uniformBallMeasure (c z : ℂ) (r : ℝ) :
    Integrable (fun w ↦ log ‖z - w‖) (uniformBallMeasure c r) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · simp [uniformBallMeasure_of_neg hr]
  · simpa using integrable_dirac (f := fun w ↦ log ‖z - w‖) (by simp)
  rw [uniformBallMeasure_of_ne_zero hr.ne', ProbabilityTheory.cond]
  exact ((locallyIntegrable_log_norm_sub z).integrableOn_isCompact
    (isCompact_closedBall c r) |>.mono_set ball_subset_closedBall).smul_measure
    (ENNReal.inv_ne_top.2 (measure_ball_pos volume c hr).ne')

/-- The integral of the logarithmic kernel `w ↦ log ‖z - w‖` over the disc `B(c, r)` is the area
`π r ^ 2` of the disc times the logarithmic potential of the uniform law on it. -/
theorem setIntegral_ball_log_norm_sub_eq_logarithmicPotential (c z : ℂ) (r : ℝ) :
    ∫ w in ball c r, log ‖z - w‖ = π * r ^ 2 * (uniformBallMeasure c r).logarithmicPotential z := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · simp [ball_eq_empty.2 hr.le, uniformBallMeasure_of_neg hr, Measure.logarithmicPotential_def]
  · simp
  have hcond := volume.toNNReal_smul_integral_cond_eq_setIntegral (ball c r)
    (fun w ↦ log ‖z - w‖) measure_ball_lt_top.ne
  rw [NNReal.smul_def, ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def,
    Complex.volume_real_ball c hr.le, smul_eq_mul] at hcond
  rw [Measure.logarithmicPotential_def, uniformBallMeasure_of_ne_zero hr.ne', hcond]

/-- The logarithmic potential of the uniform law on a disc of radius `r > 0` as the radial
integral `2 / r ^ 2 * ∫ ρ in 0..r, ρ * log (max ρ ‖z - c‖)`. -/
private theorem logarithmicPotential_uniformBallMeasure_eq_integral (c z : ℂ) {r : ℝ}
    (hr : 0 < r) :
    (uniformBallMeasure c r).logarithmicPotential z =
      2 / r ^ 2 * ∫ ρ in 0..r, ρ * log (max ρ ‖z - c‖) := by
  have hset : {w : ℂ | 0 ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ r} = closedBall c r := by
    ext w
    simp [dist_eq_norm]
  have hcl : IntegrableOn (fun w ↦ log ‖z - w‖) {w : ℂ | 0 ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ r} :=
    hset ▸ (locallyIntegrable_log_norm_sub z).integrableOn_isCompact (isCompact_closedBall c r)
  -- Integrate over the closed disc in polar coordinates about `c`.
  have hpolar : ∫ w in ball c r, log ‖z - w‖ =
      2 * π * ∫ ρ in 0..r, ρ * log (max ρ ‖z - c‖) := by
    rw [← setIntegral_congr_set (volume.addHaar_closedBall_ae_eq_ball c r), ← hset,
      integral_annulus_eq_integral_circleMap le_rfl hr.le hcl,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
    -- Jensen's formula for the circle average, written over the polar angles `[-π, π]`.
    have havg := circleAverage_log_norm_sub_const_eq_log_max (a := z) (c := c) (R := ρ)
    rw [circleAverage_eq_integral_neg_pi_pi, inv_smul_eq_iff₀ (by positivity),
      abs_of_nonneg (uIcc_of_le hr.le ▸ hρ).1] at havg
    simp_rw [norm_sub_rev z, havg, smul_eq_mul]
    ring
  -- Normalize by the area `π r ^ 2` of the disc.
  rw [← mul_right_inj' (by positivity : π * r ^ 2 ≠ 0),
    ← setIntegral_ball_log_norm_sub_eq_logarithmicPotential, hpolar]
  field_simp

/-- **The logarithmic potential of the uniform law on a disc, outside the disc.** For a radius
`r ≥ 0` and a point `z` at distance at least `r` from the center `c`, the potential is
`log ‖z - c‖`: on the logarithmic kernel the law acts like the point mass at its center. -/
theorem logarithmicPotential_uniformBallMeasure_of_le_norm_sub (c : ℂ) {r : ℝ} {z : ℂ}
    (hr : 0 ≤ r) (hz : r ≤ ‖z - c‖) :
    (uniformBallMeasure c r).logarithmicPotential z = log ‖z - c‖ := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  rw [logarithmicPotential_uniformBallMeasure_eq_integral c z hr,
    intervalIntegral.integral_congr (g := fun ρ ↦ ρ * log ‖z - c‖) fun ρ hρ ↦ ?_,
    intervalIntegral.integral_mul_const, integral_id]
  · field_simp
    ring
  · rw [uIcc_of_le hr.le] at hρ
    simp only [max_eq_right (hρ.2.trans hz)]

/-- **The logarithmic potential of the uniform law on a disc, inside the disc.** For a point `z`
at distance less than `r` from the center `c`, the potential is
`log r + (‖z - c‖ ^ 2 / r ^ 2 - 1) / 2`. -/
theorem logarithmicPotential_uniformBallMeasure_of_norm_sub_lt (c : ℂ) {r : ℝ} {z : ℂ}
    (hz : ‖z - c‖ < r) :
    (uniformBallMeasure c r).logarithmicPotential z =
      log r + (‖z - c‖ ^ 2 / r ^ 2 - 1) / 2 := by
  set d := ‖z - c‖
  have hd0 : 0 ≤ d := norm_nonneg _
  have hr : 0 < r := hd0.trans_lt hz
  -- Split the radial integral at the distance `d`, where the circles start enclosing `z`.
  have h₁ : EqOn (fun ρ ↦ ρ * log (max ρ d)) (fun ρ ↦ ρ * log d) (uIcc 0 d) := by
    intro ρ hρ
    rw [uIcc_of_le hd0] at hρ
    simp only [max_eq_right hρ.2]
  have h₂ : EqOn (fun ρ ↦ ρ * log (max ρ d)) (fun ρ ↦ ρ * log ρ) (uIcc d r) := by
    intro ρ hρ
    rw [uIcc_of_le hz.le] at hρ
    simp only [max_eq_left hρ.1]
  have hi₁ : IntervalIntegrable (fun ρ ↦ ρ * log (max ρ d)) volume 0 d :=
    (intervalIntegrable_congr (h₁.mono uIoc_subset_uIcc)).2
      ((continuous_id.mul continuous_const).intervalIntegrable 0 d)
  have hi₂ : IntervalIntegrable (fun ρ ↦ ρ * log (max ρ d)) volume d r :=
    (intervalIntegrable_congr (h₂.mono uIoc_subset_uIcc)).2
      (continuous_mul_log.intervalIntegrable d r)
  rw [logarithmicPotential_uniformBallMeasure_eq_integral c z hr,
    ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
    intervalIntegral.integral_congr h₁, intervalIntegral.integral_congr h₂,
    intervalIntegral.integral_mul_const, integral_id, TauCeti.integral_mul_log]
  field_simp
  ring

/-- **The sub-mean-value inequality for the logarithmic kernel on discs.** For a radius `r ≥ 0`
and a point `z ≠ c`, the potential of the uniform law on the disc of center `c` and radius `r` at
`z` is at least `log ‖z - c‖`, the potential of the point mass at the center. Equivalently, the
average of the subharmonic function `w ↦ log ‖z - w‖` over the disc is at least its value at the
center. The hypothesis `z ≠ c` excludes the pole, where `log ‖z - c‖` is `-∞` and Lean's
`log 0 = 0` would make the inequality false for small `r`. -/
theorem log_norm_sub_le_logarithmicPotential_uniformBallMeasure (c : ℂ) {r : ℝ} {z : ℂ}
    (hr : 0 ≤ r) (hz : z ≠ c) :
    log ‖z - c‖ ≤ (uniformBallMeasure c r).logarithmicPotential z := by
  rcases le_or_gt r ‖z - c‖ with h | h
  · rw [logarithmicPotential_uniformBallMeasure_of_le_norm_sub c hr h]
  rw [logarithmicPotential_uniformBallMeasure_of_norm_sub_lt c h]
  have hd : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have hr' : 0 < r := hd.trans h
  -- With `t = ‖z - c‖ ^ 2 / r ^ 2`, the inequality is `log t ≤ t - 1`.
  have ht : 0 < ‖z - c‖ ^ 2 / r ^ 2 := by positivity
  have hlog : log ‖z - c‖ = log r + log (‖z - c‖ ^ 2 / r ^ 2) / 2 := by
    rw [log_div (by positivity) (by positivity), log_pow, log_pow]
    push_cast
    ring
  rw [hlog]
  linarith [log_le_sub_one_of_pos ht]

open Filter InnerProductSpace Topology Laplacian in
/-- **The Laplacian of the potential of the uniform law on a disc, inside the disc.** For a point
`z` at distance less than `r` from the center `c`, the Laplacian of the potential at `z` is
`2 / r ^ 2`, which is `2π` times the density `(π r ^ 2)⁻¹` of the law. -/
theorem laplacian_logarithmicPotential_uniformBallMeasure_of_norm_sub_lt (c : ℂ) {r : ℝ} {z : ℂ}
    (hz : ‖z - c‖ < r) :
    Δ (uniformBallMeasure c r).logarithmicPotential z = 2 / r ^ 2 := by
  have hr : 0 < r := (norm_nonneg _).trans_lt hz
  have hU : (uniformBallMeasure c r).logarithmicPotential =ᶠ[𝓝 z]
      (2 * r ^ 2)⁻¹ • (fun w : ℂ ↦ ‖w - c‖ ^ 2) + fun _ ↦ log r - 2⁻¹ := by
    filter_upwards [(isOpen_lt (continuous_sub_right c).norm continuous_const).mem_nhds hz]
      with w hw
    rw [logarithmicPotential_uniformBallMeasure_of_norm_sub_lt c hw, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hsq : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w - c‖ ^ 2) z :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
  have hf : ContDiffAt ℝ 2 ((2 * r ^ 2)⁻¹ • fun w : ℂ ↦ ‖w - c‖ ^ 2) z :=
    hsq.const_smul (2 * r ^ 2)⁻¹
  have hΔ : Δ (fun w : ℂ ↦ ‖w - c‖ ^ 2) z = 4 := by
    simp only [sub_eq_add_neg, laplacian_comp_add_right (fun w : ℂ ↦ ‖w‖ ^ 2),
      laplacian_norm_sq, Complex.finrank_real_complex]
    norm_num
  rw [(laplacian_congr_nhds hU).eq_of_nhds, hf.laplacian_add contDiffAt_const,
    laplacian_smul _ hsq, laplacian_const, hΔ, Pi.zero_apply, add_zero, smul_eq_mul]
  field_simp
  norm_num

open Filter InnerProductSpace Topology in
/-- **The potential of the uniform law on a disc is harmonic off the closed disc**, where it is
`log ‖z - c‖`. For a negative radius the law is zero and so is its potential. -/
theorem harmonicAt_logarithmicPotential_uniformBallMeasure_of_lt_norm_sub (c : ℂ) {r : ℝ}
    {z : ℂ} (hz : r < ‖z - c‖) :
    HarmonicAt (uniformBallMeasure c r).logarithmicPotential z := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [uniformBallMeasure_of_neg hr]
    exact (harmonicAt_congr_nhds (.of_forall fun w ↦ by
      simp [Measure.logarithmicPotential_def])).1 (harmonicAt_const (0 : ℝ))
  have hU : (fun w : ℂ ↦ log ‖w - c‖) =ᶠ[𝓝 z] (uniformBallMeasure c r).logarithmicPotential := by
    filter_upwards [(isOpen_lt continuous_const (continuous_sub_right c).norm).mem_nhds hz]
      with w hw
    rw [logarithmicPotential_uniformBallMeasure_of_le_norm_sub c hr hw.le]
  exact (harmonicAt_congr_nhds hU).1 ((analyticAt_id.sub analyticAt_const).harmonicAt_log_norm
    (norm_pos_iff.mp (hr.trans_lt hz)))

end TauCeti.Probability
