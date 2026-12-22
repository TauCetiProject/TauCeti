/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.StochasticOrder.LikelihoodRatio

/-!
# Stochastic comparison of Gaussian laws

`TauCeti.likelihoodRatioLE_gaussianReal` compares Gaussian laws of equal variance by their means.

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

end TauCeti
