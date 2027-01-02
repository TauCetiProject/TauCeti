/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.InformationTheory.KullbackLeibler.Gaussian
public import TauCeti.InformationTheory.RenyiDivergence.RenyiMeasure
import TauCeti.Probability.Distributions.Gaussian.PDF

/-!
# Rényi divergence between Gaussian laws of a common variance

For means `m₀, m₁ ∈ ℝ` and a common nonzero variance `v`, the Hellinger integral of order `α` of
`N(m₀, v)` and `N(m₁, v)` is `exp (α (α - 1) (m₀ - m₁)² / (2v))`, and the Rényi divergence of
order `α` is `ENNReal.ofReal (α (m₀ - m₁)² / (2v))`: for `0 ≤ α` this is `α (m₀ - m₁)² / (2v)`,
linear in the order, while for `α < 0` it is truncated to `0`. At the orders `α ≠ 0, 1` the
divergence comes from the Hellinger integral, whose computation rests on completing the square: the
weighted geometric mean `φ_{m₀}^α φ_{m₁}^(1-α)` of the two densities is
`exp (α (α - 1) (m₀ - m₁)² / (2v))` times the density of `N(α m₀ + (1 - α) m₁, v)`
(`TauCeti.Probability.gaussianPDF_rpow_mul_rpow_one_sub`), whose integral is `1`. At order `1` the
divergence is the Kullback–Leibler divergence of the two laws, and at order `0` it is `0` because
the two laws are mutually absolutely continuous.

For `α ≥ 0`, the same computation identifies the Rényi measure of order `α`, the normalized
geometric mean of the two laws, as the Gaussian law `N(α m₀ + (1 - α) m₁, v)`.

These are the values behind the Gaussian mechanism of Rényi differential privacy.

## Main results

* `TauCeti.hellingerIntegral_gaussianReal`: the Hellinger integral of two Gaussian laws of a
  common nonzero variance, for every real order.
* `TauCeti.renyiDiv_gaussianReal`: their Rényi divergence `ENNReal.ofReal (α (m₀ - m₁)² / (2v))`,
  for every order `α`; this is `α (m₀ - m₁)² / (2v)` for `0 ≤ α` and `0` for `α < 0`.
* `TauCeti.renyiMeasure_gaussianReal`: their Rényi measure of order `α ≥ 0` is
  `N(α m₀ + (1 - α) m₁, v)`.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459: equation (10), p. 4.
* I. Mironov, *Rényi differential privacy*, CSF 2017, arXiv:1702.07476: Proposition 7, p. 8.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- The Hellinger integral of order `α` of the Gaussian laws `N(m₀, v)` and `N(m₁, v)` with a
common nonzero variance `v` is `exp (α (α - 1) (m₀ - m₁)² / (2v))`, for every real `α`. -/
theorem hellingerIntegral_gaussianReal (α m₀ m₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    hellingerIntegral α (gaussianReal m₀ v) (gaussianReal m₁ v) =
      ENNReal.ofReal (Real.exp (α * (α - 1) * (m₀ - m₁) ^ 2 / (2 * v))) := by
  rw [hellingerIntegral_eq_lintegral (gaussianReal_absolutelyContinuous m₀ hv)
    (gaussianReal_absolutelyContinuous m₁ hv)]
  calc ∫⁻ y, (gaussianReal m₀ v).rnDeriv volume y ^ α *
        (gaussianReal m₁ v).rnDeriv volume y ^ (1 - α)
      = ∫⁻ y, ENNReal.ofReal (Real.exp (α * (α - 1) * (m₀ - m₁) ^ 2 / (2 * v))) *
          gaussianPDF (α * m₀ + (1 - α) * m₁) v y := by
        refine lintegral_congr_ae ?_
        filter_upwards [rnDeriv_gaussianReal m₀ v, rnDeriv_gaussianReal m₁ v] with y h₀ h₁
        rw [h₀, h₁, Probability.gaussianPDF_rpow_mul_rpow_one_sub m₀ m₁ v]
    _ = ENNReal.ofReal (Real.exp (α * (α - 1) * (m₀ - m₁) ^ 2 / (2 * v))) := by
        rw [lintegral_const_mul _ (measurable_gaussianPDF _ v), lintegral_gaussianPDF_eq_one _ hv,
          mul_one]

/-- The Rényi divergence of order `α` between the Gaussian laws `N(m₀, v)` and `N(m₁, v)` with a
common nonzero variance `v` is `ENNReal.ofReal (α (m₀ - m₁)² / (2v))`, for every order `α`:
that is, `α (m₀ - m₁)² / (2v)` for `0 ≤ α`, and `0` for `α < 0`
(van Erven and Harremoës, (10); Mironov, Proposition 7). -/
theorem renyiDiv_gaussianReal (α m₀ m₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    renyiDiv α (gaussianReal m₀ v) (gaussianReal m₁ v) =
      ENNReal.ofReal (α * (m₀ - m₁) ^ 2 / (2 * v)) := by
  rcases eq_or_ne α 0 with rfl | hα₀
  · simpa using (gaussianReal_absolutelyContinuous m₁ hv).trans
      (gaussianReal_absolutelyContinuous' m₀ hv)
  rcases eq_or_ne α 1 with rfl | hα
  · rw [Measure.renyiDiv_one, Real.klDiv_gaussianReal m₀ m₁ hv, one_mul]
  have hH := hellingerIntegral_gaussianReal α m₀ m₁ hv
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα₀ hα (by simp [hH, Real.exp_pos])
    (by simp [hH]), hH, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  congr 1
  field_simp [sub_ne_zero.mpr hα]

/-- The Rényi measure of order `α ≥ 0` of the Gaussian laws `N(m₀, v)` and `N(m₁, v)` with a common
nonzero variance `v` is the Gaussian law `N(α m₀ + (1 - α) m₁, v)`. -/
theorem renyiMeasure_gaussianReal {α : ℝ} (hα : 0 ≤ α) (m₀ m₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    renyiMeasure α (gaussianReal m₀ v) (gaussianReal m₁ v) =
      gaussianReal (α * m₀ + (1 - α) * m₁) v := by
  rcases eq_or_ne α 1 with rfl | hα1
  · simp
  have hR : renyiMeasureExponent α (gaussianReal m₀ v) (gaussianReal m₁ v) =
      (1 - α) * (α * (m₀ - m₁) ^ 2 / (2 * v)) := by
    rcases hα.eq_or_lt with rfl | hα0
    · have hac := (gaussianReal_absolutelyContinuous m₁ hv).trans
        (gaussianReal_absolutelyContinuous' m₀ hv)
      simp [renyiMeasureExponent_zero_of_absolutelyContinuous hac]
    · rw [renyiMeasureExponent_eq_mul_toReal_renyiDiv, renyiDiv_gaussianReal α m₀ m₁ hv,
        ENNReal.toReal_ofReal (by positivity)]
  rw [renyiMeasure_eq_withDensity (gaussianReal_absolutelyContinuous m₀ hv)
    (gaussianReal_absolutelyContinuous m₁ hv), hR,
    gaussianReal_of_var_ne_zero (α * m₀ + (1 - α) * m₁) hv]
  -- The constant from completing the square is the inverse of the normalization.
  have hexp : α * (α - 1) * (m₀ - m₁) ^ 2 / (2 * v) + (1 - α) * (α * (m₀ - m₁) ^ 2 / (2 * v)) =
      0 := by ring
  refine withDensity_congr_ae ?_
  filter_upwards [rnDeriv_gaussianReal m₀ v, rnDeriv_gaussianReal m₁ v] with y h₀ h₁
  rw [h₀, h₁, Probability.gaussianPDF_rpow_mul_rpow_one_sub m₀ m₁ v, mul_right_comm,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hexp, Real.exp_zero,
    ENNReal.ofReal_one, one_mul]

end TauCeti
