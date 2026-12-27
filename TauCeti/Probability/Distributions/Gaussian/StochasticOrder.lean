/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.StochasticOrder.LikelihoodRatio
public import TauCeti.Probability.StochasticOrder.LocationScale
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.StochasticOrder.Integral

/-!
# Stochastic comparison of Gaussian laws

`TauCeti.likelihoodRatioLE_gaussianReal` compares Gaussian laws of equal variance by their means.
`TauCeti.dispersiveLE_gaussianReal_iff` compares arbitrary Gaussian laws by their variances.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer Series in Statistics,
  Springer, 2007: §1.C, (1.C.1), p. 42.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace TauCeti

/-- **Gaussian laws of a common variance increase in the likelihood ratio order with the mean**,
including variance `0`, where they are Dirac laws. For `v ≠ 0` the density ratio is a positive
multiple of `exp ((m₂ - m₁) x / v)`. -/
theorem likelihoodRatioLE_gaussianReal {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂) (v : ℝ≥0) :
    LikelihoodRatioLE (gaussianReal m₁ v) (gaussianReal m₂ v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using likelihoodRatioLE_dirac_dirac hm
  refine likelihoodRatioLE_withDensity_of_forall (measurable_gaussianPDF _ _).aemeasurable
    (measurable_gaussianPDF _ _).aemeasurable (gaussianReal_of_var_ne_zero _ hv)
    (gaussianReal_of_var_ne_zero _ hv) fun x y hxy ↦ ?_
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [gaussianPDFReal, mul_mul_mul_comm _ (exp _), ← exp_add]
  have hv' : (0 : ℝ) < 2 * v := by positivity
  -- `(x - m₁)² + (y - m₂)² ≤ (y - m₁)² + (x - m₂)²`, since the difference is `2 (m₂ - m₁) (y - x)`.
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
  rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hv']
  nlinarith [mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 hxy)]

/-- The dispersive order between Gaussian laws compares their variances, including zero.
The means need not agree. -/
theorem dispersiveLE_gaussianReal_iff {m n : ℝ} {v w : ℝ≥0} :
    DispersiveLE (gaussianReal m v) (gaussianReal n w) ↔ v ≤ w := by
  have he (x : ℝ) (u : ℝ≥0) :
      (gaussianReal 0 1).map (fun y ↦ x + √(u : ℝ) * y) = gaussianReal x u := by
    rw [Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
    exact congrArg (gaussianReal x) (NNReal.eq (sq_sqrt u.coe_nonneg))
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [← he m v, ← he n w, dispersiveLE_map_const_add_const_mul_iff _ _
    (sqrt_nonneg _) (sqrt_nonneg _), or_iff_left (Measure.not_isDegenerate_of_nullSingletonClass _),
    sqrt_le_sqrt_iff w.coe_nonneg]
  exact NNReal.coe_le_coe

/-- A downward shift of the mean combined with an increase in variance gives dispersive
order without usual stochastic order. For instance take means 0 and −5, variances 1 and 4. -/
theorem dispersiveLE_gaussianReal_and_not_cdf_le {m n : ℝ} {v w : ℝ≥0} (hnm : n < m)
    (hvw : v ≤ w) :
    DispersiveLE (gaussianReal m v) (gaussianReal n w) ∧
      ¬ ∀ x, cdf (gaussianReal n w) x ≤ cdf (gaussianReal m v) x := by
  refine ⟨dispersiveLE_gaussianReal_iff.mpr hvw, fun h ↦ hnm.not_ge ?_⟩
  simpa only [id_eq, integral_id_gaussianReal] using
    Measure.cdf_le_iff_integral_le_of_monotone.mp h id monotone_id
      IsGaussian.integrable_id IsGaussian.integrable_id

end TauCeti
