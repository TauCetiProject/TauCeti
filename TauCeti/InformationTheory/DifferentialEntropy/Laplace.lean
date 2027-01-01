/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.InformationTheory.DifferentialEntropy.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic
import TauCeti.InformationTheory.DifferentialEntropy.Gaussian
import TauCeti.Probability.Moments.Variance

/-!
# Differential entropy of the Laplace law

The Laplace law with location `μ` and scale `b > 0`, of density `(2b)⁻¹ exp (-|x - μ| / b)`, has
differential entropy `1 + log (2b)` (`TauCeti.Probability.differentialEntropy_laplaceMeasure`): the
logarithm of its density is `-log (2b) - |x - μ| / b`, and `|x - μ|` has mean `b`.

Its divergence from a Gaussian law `N(m, v)` follows
(`TauCeti.Probability.klDiv_laplaceMeasure_gaussianReal`). Against the Gaussian with the same mean
and variance `2b²` it is `(log π - 1) / 2`, whatever the location and the scale
(`TauCeti.Probability.klDiv_laplaceMeasure_gaussianReal_variance`). This is the amount by which
the entropy of a Laplace law falls short of the Gaussian maximum
`TauCeti.differentialEntropy_le_of_variance`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped NNReal

namespace TauCeti.Probability

variable {b : ℝ}

/-- **Differential entropy of the Laplace law.** The Laplace law with location `μ` and scale
`b > 0` has differential entropy `1 + log (2b)`. -/
theorem differentialEntropy_laplaceMeasure (hb : 0 < b) (μ : ℝ) :
    differentialEntropy (laplaceMeasure μ b) = ((1 + Real.log (2 * b) : ℝ) : EReal) := by
  have := isProbabilityMeasure_laplaceMeasure hb μ
  have hac : laplaceMeasure μ b ≪ volume := by
    rw [laplaceMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hlog (x : ℝ) : Real.log (laplacePDFReal μ b x) = -Real.log (2 * b) - b⁻¹ * |x - μ| := by
    rw [laplacePDFReal_of_pos hb, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv,
      Real.log_exp]
    ring
  have hae : (fun x ↦ ((laplaceMeasure μ b).rnDeriv volume x).toReal *
      Real.log ((laplaceMeasure μ b).rnDeriv volume x).toReal) =ᵐ[volume]
      fun x ↦ laplacePDFReal μ b x • (-Real.log (2 * b) - b⁻¹ * |x - μ|) := by
    filter_upwards [rnDeriv_laplaceMeasure μ b] with x hx
    rw [hx, toReal_laplacePDF, hlog, smul_eq_mul]
  have habs : Integrable (fun x ↦ b⁻¹ * |x - μ|) (laplaceMeasure μ b) :=
    (integrable_sub_const_laplaceMeasure μ).abs.const_mul _
  have hint : Integrable (fun x ↦ -Real.log (2 * b) - b⁻¹ * |x - μ|) (laplaceMeasure μ b) :=
    (integrable_const _).sub habs
  have hmean : ∫ x, |x - μ| ∂laplaceMeasure μ b = b := by
    simpa using integral_pow_abs_sub_laplaceMeasure hb μ 1
  -- The entropy is minus the mean of the logarithm of the density.
  have hentropy : differentialEntropy (laplaceMeasure μ b) =
      ((-∫ x, (-Real.log (2 * b) - b⁻¹ * |x - μ|) ∂laplaceMeasure μ b : ℝ) : EReal) := by
    rw [differentialEntropy_eq_neg_boltzmannEntropy, boltzmannEntropy_of_integrable hac
        (((integrable_laplaceMeasure_iff μ b).1 hint).congr hae.symm), integral_congr_ae hae,
      integral_laplaceMeasure_eq, EReal.coe_neg]
  have hexp : ∫ x, (-Real.log (2 * b) - b⁻¹ * |x - μ|) ∂laplaceMeasure μ b =
      -Real.log (2 * b) - 1 := by
    rw [integral_sub (integrable_const _) habs]
    simp [integral_const_mul, hmean, hb.ne']
  rw [hentropy, hexp, neg_sub, sub_neg_eq_add]

/-- **Divergence of a Laplace law from a Gaussian law.** For a scale `b > 0` and a variance
`v ≠ 0`, the divergence of the Laplace law with location `μ` from `N(m, v)` is
`(1/2) log (2πv) + (2b² + (μ - m)²) / (2v) - (1 + log (2b))`. -/
theorem klDiv_laplaceMeasure_gaussianReal (hb : 0 < b) (μ m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (klDiv (laplaceMeasure μ b) (gaussianReal m v) : EReal) =
      ((Real.log (2 * π * v) / 2 + (2 * b ^ 2 + (μ - m) ^ 2) / (2 * v) -
        (1 + Real.log (2 * b)) : ℝ) : EReal) := by
  have := isProbabilityMeasure_laplaceMeasure hb μ
  rw [klDiv_gaussianReal_eq_sub_differentialEntropy (memLp_id_laplaceMeasure μ b 2) m hv,
    differentialEntropy_laplaceMeasure hb, ← EReal.coe_sub]
  have h := integral_sub_sq_eq_variance_add (memLp_id_laplaceMeasure μ b 2) m
  simp only [id_eq, variance_id_laplaceMeasure hb, integral_id_laplaceMeasure hb] at h
  rw [h]

/-- **The Gaussian entropy gap of the Laplace law.** The divergence of a Laplace law of scale
`b > 0` from the Gaussian law with the same mean and variance `2b²` is `(log π - 1) / 2`,
independently of the location and the scale. -/
theorem klDiv_laplaceMeasure_gaussianReal_variance (hb : 0 < b) (μ : ℝ) :
    (klDiv (laplaceMeasure μ b) (gaussianReal μ (2 * b ^ 2).toNNReal) : EReal) =
      (((Real.log π - 1) / 2 : ℝ) : EReal) := by
  have hv : 0 < 2 * b ^ 2 := by positivity
  rw [klDiv_laplaceMeasure_gaussianReal hb μ μ (Real.toNNReal_pos.2 hv).ne',
    Real.coe_toNNReal _ hv.le]
  have hlog : Real.log (2 * π * (2 * b ^ 2)) = Real.log π + 2 * Real.log (2 * b) := by
    rw [show 2 * π * (2 * b ^ 2) = π * (2 * b) ^ 2 by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
  congr 1
  rw [hlog]
  field_simp
  ring

end TauCeti.Probability
