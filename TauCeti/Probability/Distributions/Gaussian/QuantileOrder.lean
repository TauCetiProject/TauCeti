/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.StochasticOrder
public import TauCeti.Probability.StochasticOrder.HazardRate
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Gaussian order comparisons from quantiles

For real Gaussian laws, including point masses, the usual stochastic order, hazard rate
order, reversed hazard rate order and likelihood ratio order all compare the means at
a common variance. With different variances the cumulative distribution functions cross.

For necessity, evaluating the two quantiles at the standard Gaussian cdf turns the
comparison into an inequality between affine functions on the entire real line. Their
slopes must agree. Sufficiency follows from `TauCeti.likelihoodRatioLE_gaussianReal`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace TauCeti

variable {m n : ℝ} {v w : ℝ≥0}

namespace Probability

/-- A Gaussian cdf lies everywhere below another exactly when the means are ordered in
the reverse direction and the variances agree. Either variance may vanish. -/
theorem cdf_gaussianReal_le_iff :
    (∀ x, cdf (gaussianReal n w) x ≤ cdf (gaussianReal m v) x) ↔ m ≤ n ∧ v = w := by
  refine ⟨fun h ↦ ?_, fun ⟨hm, hv⟩ ↦ ?_⟩
  · have hq (t : ℝ) : m + √(v : ℝ) * t ≤ n + √(w : ℝ) * t := by
      have hu : cdf (gaussianReal 0 1) t ∈ Ioo (0 : ℝ) 1 :=
        ⟨cdf_gaussianReal_pos _ one_ne_zero _, cdf_gaussianReal_lt_one _ one_ne_zero _⟩
      have hle := (Measure.cdf_le_iff_quantile_le _ _).mp h _ hu.1 hu.2
      rwa [quantile_gaussianReal_eq_add_mul m v hu, quantile_gaussianReal_eq_add_mul n w hu,
        quantile_cdf_gaussianReal 0 one_ne_zero] at hle
    refine ⟨by simpa using hq 0, ?_⟩
    apply NNReal.eq
    apply (Real.sqrt_inj v.coe_nonneg w.coe_nonneg).mp
    by_contra hne
    let t := (n - m + 1) / (√(v : ℝ) - √(w : ℝ))
    have ht : (√(v : ℝ) - √(w : ℝ)) * t = n - m + 1 :=
      mul_div_cancel₀ _ (sub_ne_zero.mpr hne)
    linarith only [hq t, ht]
  · subst w
    exact (likelihoodRatioLE_gaussianReal hm v).hazardRateLE.cdf_le

/-- With unequal variances, each Gaussian cdf is strictly larger than the other somewhere. -/
theorem exists_cdf_gaussianReal_lt_and_gt (m n : ℝ) (h : v ≠ w) :
    (∃ x, cdf (gaussianReal m v) x < cdf (gaussianReal n w) x) ∧
      ∃ y, cdf (gaussianReal n w) y < cdf (gaussianReal m v) y := by
  simp only [← not_le, ← not_forall, cdf_gaussianReal_le_iff, h, h.symm, and_false,
    not_false_eq_true, and_self]

end Probability

/-- Gaussian hazard rate order is equivalent to ordered means and equal variances. -/
theorem hazardRateLE_gaussianReal_iff :
    HazardRateLE (gaussianReal m v) (gaussianReal n w) ↔ m ≤ n ∧ v = w := by
  refine ⟨fun h ↦ Probability.cdf_gaussianReal_le_iff.mp h.cdf_le, fun ⟨hm, hv⟩ ↦ ?_⟩
  subst w
  exact (likelihoodRatioLE_gaussianReal hm v).hazardRateLE

/-- The reversed hazard rate order has the same parameter criterion for Gaussian laws. -/
theorem reversedHazardRateLE_gaussianReal_iff :
    ReversedHazardRateLE (gaussianReal m v) (gaussianReal n w) ↔ m ≤ n ∧ v = w := by
  refine ⟨fun h ↦ Probability.cdf_gaussianReal_le_iff.mp h.cdf_le, fun ⟨hm, hv⟩ ↦ ?_⟩
  subst w
  exact (likelihoodRatioLE_gaussianReal hm v).reversedHazardRateLE

/-- Gaussian likelihood ratio order also forces the variances to agree. -/
theorem likelihoodRatioLE_gaussianReal_iff :
    LikelihoodRatioLE (gaussianReal m v) (gaussianReal n w) ↔ m ≤ n ∧ v = w := by
  refine ⟨fun h ↦ hazardRateLE_gaussianReal_iff.mp h.hazardRateLE, fun ⟨hm, hv⟩ ↦ ?_⟩
  subst w
  exact likelihoodRatioLE_gaussianReal hm v

end TauCeti
