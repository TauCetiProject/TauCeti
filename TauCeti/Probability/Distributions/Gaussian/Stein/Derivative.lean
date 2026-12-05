/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Probability.Distributions.Gaussian.Stein.Solution
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# A pointwise envelope for the first Stein derivative

For the standard Gaussian density `φ` and distribution function `Φ`, the derivative of the
Stein solution of a `K`-Lipschitz test function is bounded by `K g(w)`, where

`g(w) = 2 φ(w) + 2 w (2 Φ(w) - 1) - 2 w² Φ(w) (1 - Φ(w)) / φ(w)`.

This envelope is exact: the test function `x ↦ |x - w|` attains it at `w`. The representation
of the derivative by two integrals of increments of the test function isolates nonnegative
coefficients, whose signs follow from Mills' inequality. It reduces the uniform first
Stein derivative bound to a bound on this explicit scalar function.

## References

* L. H. Y. Chen, L. Goldstein and Q.-M. Shao, *Normal Approximation by Stein's Method*,
  Springer, 2011, Lemma 2.4.
* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), Lemma 2.5.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace TauCeti.Probability

/-- The exact pointwise envelope for the first Stein derivative over `1`-Lipschitz tests. -/
noncomputable def steinDerivativeEnvelope (w : ℝ) : ℝ :=
  2 * gaussianPDFReal 0 1 w + 2 * w * (2 * cdf (gaussianReal 0 1) w - 1) -
    2 * w ^ 2 * cdf (gaussianReal 0 1) w * (1 - cdf (gaussianReal 0 1) w) /
      gaussianPDFReal 0 1 w

/-- The closed formula for the first Stein derivative envelope. -/
theorem steinDerivativeEnvelope_def (w : ℝ) :
    steinDerivativeEnvelope w =
      2 * gaussianPDFReal 0 1 w + 2 * w * (2 * cdf (gaussianReal 0 1) w - 1) -
        2 * w ^ 2 * cdf (gaussianReal 0 1) w * (1 - cdf (gaussianReal 0 1) w) /
          gaussianPDFReal 0 1 w := (rfl)

/-- The envelope is even, by symmetry of the standard Gaussian. -/
@[simp]
theorem steinDerivativeEnvelope_neg (w : ℝ) :
    steinDerivativeEnvelope (-w) = steinDerivativeEnvelope w := by
  simp only [steinDerivativeEnvelope_def, gaussianPDFReal_zero_neg,
    cdf_gaussianReal_zero_one_neg]
  ring

/-- The derivative of the Stein solution as a nonnegative combination of two integrals of
`h(w) - h(t)`, one on either side of `w`. -/
theorem deriv_steinSolution_eq_integral_sub {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal 0 1)) {w : ℝ} (hc : ContinuousAt h w) :
    deriv (steinSolution h) w =
      (1 - w * ((1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w)) *
          (∫ t in Iic w, h w - h t ∂gaussianReal 0 1) +
        (1 + w * (cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w)) *
          (∫ t in Ioi w, h w - h t ∂gaussianReal 0 1) := by
  have hi : Integrable (fun t => h w - h t) (gaussianReal 0 1) :=
    (integrable_const _).sub hh
  have hsum := intervalIntegral.integral_Iic_add_Ioi
    (b := w) hi.integrableOn hi.integrableOn
  simp only [integral_sub (integrable_const _) hh, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at hsum
  rw [deriv_steinSolution hh hc, steinSolution_eq_integral_sub hh]
  linear_combination -hsum

/-- A nonnegative-kernel representation of the envelope. The two integrals are the first
absolute moments on the two sides of the evaluation point. -/
theorem steinDerivativeEnvelope_eq_integral (w : ℝ) :
    steinDerivativeEnvelope w =
      (1 - w * ((1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w)) *
          (∫ t in Iic w, w - t ∂gaussianReal 0 1) +
        (1 + w * (cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w)) *
          (∫ t in Ioi w, t - w ∂gaussianReal 0 1) := by
  have hφ := (gaussianPDFReal_pos 0 1 w one_ne_zero).ne'
  -- The known solution of the identity test evaluates the left truncated first moment.
  have hid := steinSolution_eq_integral_gaussianReal (id : ℝ → ℝ) w
  simp only [steinSolution_id, Pi.neg_apply, Pi.one_apply, id_eq,
    integral_id_gaussianReal, sub_zero] at hid
  have hleft := (div_eq_iff hφ).mp hid.symm
  have hi : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hsum := intervalIntegral.integral_Iic_add_Ioi
    (b := w) hi.integrableOn hi.integrableOn
  simp only [integral_id_gaussianReal] at hsum
  have hright : (∫ t in Ioi w, t ∂gaussianReal 0 1) = gaussianPDFReal 0 1 w := by
    linarith
  simp only [integral_sub (integrable_const _).integrableOn hi.integrableOn,
    integral_sub hi.integrableOn (integrable_const _).integrableOn, setIntegral_const,
    smul_eq_mul, ← cdf_eq_real, Measure.measureReal_Ioi_eq_one_sub_cdf, hleft, hright,
    steinDerivativeEnvelope_def]
  field_simp
  ring

/-- A `K`-Lipschitz test function has first Stein derivative bounded by `K` times the
explicit Gaussian envelope. -/
theorem abs_deriv_steinSolution_le_envelope {K : ℝ≥0} {h : ℝ → ℝ}
    (hh : LipschitzWith K h) (w : ℝ) :
    |deriv (steinSolution h) w| ≤ K * steinDerivativeEnvelope w := by
  have hint : Integrable h (gaussianReal 0 1) := IsGaussian.integrable_of_lipschitzWith hh
  have hi : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hL : |∫ t in Iic w, h w - h t ∂gaussianReal 0 1| ≤
      K * ∫ t in Iic w, w - t ∂gaussianReal 0 1 := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le
      (((integrable_const w).sub hi).const_mul (K : ℝ)).integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    exact (hh.norm_sub_le w t).trans_eq (by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht)])
  have hR : |∫ t in Ioi w, h w - h t ∂gaussianReal 0 1| ≤
      K * ∫ t in Ioi w, t - w ∂gaussianReal 0 1 := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le
      ((hi.sub (integrable_const w)).const_mul (K : ℝ)).integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hh.norm_sub_le w t).trans_eq (by
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht.le)]
      ring)
  have hα : 0 ≤ 1 - w * ((1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w) := by
    have h := one_add_mul_cdf_div_gaussianPDFReal_nonneg (-w)
    simpa only [cdf_gaussianReal_zero_one_neg, gaussianPDFReal_zero_neg,
      neg_mul, ← sub_eq_add_neg] using h
  have hβ := one_add_mul_cdf_div_gaussianPDFReal_nonneg w
  rw [deriv_steinSolution_eq_integral_sub hint hh.continuous.continuousAt,
    steinDerivativeEnvelope_eq_integral]
  calc |(1 - w * ((1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w)) * _ +
        (1 + w * (cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w)) * _|
      ≤ (1 - w * ((1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w)) *
          |∫ t in Iic w, h w - h t ∂gaussianReal 0 1| +
        (1 + w * (cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w)) *
          |∫ t in Ioi w, h w - h t ∂gaussianReal 0 1| := by
            simpa only [abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ] using abs_add_le
              ((1 - w * ((1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w)) *
                (∫ t in Iic w, h w - h t ∂gaussianReal 0 1))
              ((1 + w * (cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w)) *
                (∫ t in Ioi w, h w - h t ∂gaussianReal 0 1))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hL hα, mul_le_mul_of_nonneg_left hR hβ]

/-- The Gaussian envelope is nonnegative at every point. -/
theorem steinDerivativeEnvelope_nonneg (w : ℝ) : 0 ≤ steinDerivativeEnvelope w := by
  have h := abs_deriv_steinSolution_le_envelope
    (LipschitzWith.const' (0 : ℝ) (K := 1)) w
  simpa only [NNReal.coe_one, one_mul, steinSolution_const, deriv_zero, Pi.zero_apply,
    abs_zero] using h

/-- At its corner, the absolute-distance test has Stein derivative equal to the negative
of the envelope. The Stein solution itself is differentiable even at this corner. -/
theorem deriv_steinSolution_abs_sub (w : ℝ) :
    deriv (steinSolution (fun t => |t - w|)) w = -steinDerivativeEnvelope w := by
  have hLip : LipschitzWith 1 (fun t : ℝ => |t - w|) := by
    simpa only [Real.dist_eq] using LipschitzWith.dist_left w
  have hL : (∫ t in Iic w, |t - w| ∂gaussianReal 0 1) =
      ∫ t in Iic w, w - t ∂gaussianReal 0 1 := by
    refine setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
    rw [abs_of_nonpos (sub_nonpos.mpr ht)]
    ring
  have hR : (∫ t in Ioi w, |t - w| ∂gaussianReal 0 1) =
      ∫ t in Ioi w, t - w ∂gaussianReal 0 1 := by
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht =>
      abs_of_nonneg (sub_nonneg.mpr ht.le)
  rw [deriv_steinSolution_eq_integral_sub (IsGaussian.integrable_of_lipschitzWith hLip)
    hLip.continuous.continuousAt, steinDerivativeEnvelope_eq_integral]
  simp only [sub_self, abs_zero, zero_sub, integral_neg, hL, hR]
  ring

/-- The pointwise derivative bound is attained by an absolute-distance test. -/
theorem abs_deriv_steinSolution_abs_sub (w : ℝ) :
    |deriv (steinSolution (fun t => |t - w|)) w| = steinDerivativeEnvelope w := by
  rw [deriv_steinSolution_abs_sub, abs_neg, abs_of_nonneg (steinDerivativeEnvelope_nonneg w)]

/-- The envelope at zero is the first absolute moment of a standard Gaussian. -/
@[simp]
theorem steinDerivativeEnvelope_zero : steinDerivativeEnvelope 0 = √(2 / π) := by
  rw [steinDerivativeEnvelope_eq_integral]
  simp only [zero_mul, sub_zero, zero_sub, add_zero, one_mul]
  have hL : (∫ t in Iic (0 : ℝ), -t ∂gaussianReal 0 1) =
      ∫ t in Iic (0 : ℝ), |t| ∂gaussianReal 0 1 := by
    exact setIntegral_congr_fun measurableSet_Iic fun t ht => (abs_of_nonpos ht).symm
  have hR : (∫ t in Ioi (0 : ℝ), t ∂gaussianReal 0 1) =
      ∫ t in Ioi (0 : ℝ), |t| ∂gaussianReal 0 1 := by
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => (abs_of_nonneg ht.le).symm
  rw [hL, hR, intervalIntegral.integral_Iic_add_Ioi]
  · simpa only [NNReal.coe_one, mul_one] using integral_abs_gaussianReal 1
  · exact (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)).abs.integrableOn
  · exact (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)).abs.integrableOn

end TauCeti.Probability
