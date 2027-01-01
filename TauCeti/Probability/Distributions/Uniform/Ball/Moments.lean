/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Ball.Basic
public import TauCeti.Probability.Moments.SecondOrder
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedMeasure

/-!
# Second moments of the uniform measure of a ball

Among the probability measures `μ` with a finite second moment and `μ ≤ (ν B)⁻¹ • ν`, the uniform
measure `ν[|B]` of a ball `B` centred at `c` minimizes the second moment `∫ ‖x - c‖ ^ 2`
(`MeasureTheory.MemLp.integral_norm_sub_sq_cond_ball_le`). This is an instance of the bathtub
principle, and holds for any reference measure `ν`. In particular it applies to the uniform measure
of a set of the same `ν`-measure as `B`, when that measure has a finite second moment.

For Lebesgue measure and a ball of radius `r > 0` centred at the origin, the covariance of the
uniform measure is `(r ^ 2 / (n + 2)) • id`, where `n` is the dimension
(`TauCeti.isCenteredWithCovariance_cond_ball`).

## References

* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS, 2001, Theorem 1.14 (bathtub principle).
-/

public section

open MeasureTheory ProbabilityTheory Module Metric
open scoped ENNReal

/-- **A ball minimizes the second moment about its center.** Let `μ` be a probability measure with a
finite second moment whose density with respect to a measure `ν` is at most `(ν B)⁻¹`, where
`B = ball c r`. Then `∫ ‖x - c‖ ^ 2` is at least as large for `μ` as for the uniform measure of `B`.
In particular this holds for the uniform measure of a set of the same `ν`-measure as `B`, when that
measure has a finite second moment. -/
theorem MeasureTheory.MemLp.integral_norm_sub_sq_cond_ball_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) {c : E} {r : ℝ} (hμ : μ ≤ (ν (ball c r))⁻¹ • ν) :
    ∫ x, ‖x - c‖ ^ 2 ∂ν[|ball c r] ≤ ∫ x, ‖x - c‖ ^ 2 ∂μ := by
  rcases eq_or_ne (ν (ball c r)) 0 with h0 | h0
  · rw [cond_eq_zero_of_meas_eq_zero h0, integral_zero_measure]
    exact integral_nonneg fun x ↦ sq_nonneg ‖x - c‖
  have htop : ν (ball c r) ≠ ∞ := fun h ↦ IsProbabilityMeasure.ne_zero μ
    (Measure.nonpos_iff_eq_zero'.1 (by simpa [h] using hμ))
  have hcond : ν[|ball c r] = ((ν (ball c r))⁻¹ • ν).restrict (ball c r) := by
    rw [ProbabilityTheory.cond, Measure.restrict_smul]
  have hint : Integrable (fun x ↦ ‖x - c‖ ^ 2) μ :=
    (h2.sub (memLp_const c)).integrable_norm_pow two_ne_zero
  have hunit : ((ν (ball c r))⁻¹ • ν) (ball c r) = 1 := by
    simp [ENNReal.inv_mul_cancel h0 htop]
  have key := TauCeti.setLIntegral_le_lintegral_of_restrict_le (μ := μ)
    (c := ENNReal.ofReal (r ^ 2)) (f := fun x ↦ ENNReal.ofReal (‖x - c‖ ^ 2))
    (hunit.trans_ne ENNReal.one_ne_top) (Measure.restrict_mono_measure hμ _)
    (by rw [hunit, measure_univ])
    (.of_forall fun x hx ↦ by
      have := (mem_ball_iff_norm.1 hx).le
      gcongr)
    (.of_forall fun x hx ↦ by
      have hx' := not_lt.1 (mem_ball_iff_norm.not.1 hx)
      have hr : 0 ≤ r := (nonempty_ball.1 (nonempty_of_measure_ne_zero h0)).le
      gcongr)
  have hmeas : Measurable fun x : E ↦ ‖x - c‖ ^ 2 := by fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ by positivity)
      hmeas.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ by positivity)
      hmeas.aestronglyMeasurable, hcond]
  exact ENNReal.toReal_mono hint.lintegral_lt_top.ne key

namespace TauCeti

/-- The uniform measure of a ball of radius `r` centred at the origin, in dimension `n`, is centred
with covariance operator `(r ^ 2 / (n + 2)) • id`. -/
theorem isCenteredWithCovariance_cond_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {r : ℝ}
    (hr : 0 < r) :
    IsCenteredWithCovariance id ((r ^ 2 / (finrank ℝ E + 2)) • LinearMap.id)
      (volume[|ball (0 : E) r]) := by
  rw [← Probability.uniformBallMeasure_of_ne_zero hr.ne',
    isCenteredWithCovariance_iff_covarianceBilin]
  refine ⟨Probability.memLp_id_uniformBallMeasure 0 r 2,
    Probability.integral_id_uniformBallMeasure 0 hr.le, fun u v ↦ ?_⟩
  rw [Measure.map_id, Probability.covarianceBilin_uniformBallMeasure 0 hr.le]
  simp [innerSL_apply_apply ℝ, inner_smul_right]

end TauCeti
