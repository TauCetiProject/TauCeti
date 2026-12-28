/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.InformationTheory.RenyiDivergence.Basic
import TauCeti.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.Probability.Distributions.Gaussian.PDF

/-!
# Rényi divergence between Gaussian laws of a common variance

For means `m₀, m₁ ∈ ℝ` and a common nonzero variance `v`, the Hellinger integral of order `α` of
`N(m₀, v)` and `N(m₁, v)` is `exp (α (α - 1) (m₀ - m₁)² / (2v))`, and so the Rényi divergence of
order `α` is `ENNReal.ofReal (α (m₀ - m₁)² / (2v))`: for `0 ≤ α` this is `α (m₀ - m₁)² / (2v)`,
linear in the order, while for `α < 0` it is truncated to `0`. At order `1` it is the
Kullback–Leibler divergence of the two laws. At the other orders the computation rests on
completing the square: the weighted geometric mean `φ_{m₀}^α φ_{m₁}^(1-α)` of the two densities is
`exp (α (α - 1) (m₀ - m₁)² / (2v))` times the density of `N(α m₀ + (1 - α) m₁, v)`
(`TauCeti.Probability.gaussianPDF_rpow_mul_rpow_one_sub`), whose integral is `1`.

These are the values behind the Gaussian mechanism of Rényi differential privacy.

## Main results

* `TauCeti.hellingerIntegral_gaussianReal`: the Hellinger integral of two Gaussian laws of a
  common nonzero variance, for every real order.
* `TauCeti.renyiDiv_gaussianReal`: their Rényi divergence `ENNReal.ofReal (α (m₀ - m₁)² / (2v))`,
  for every order `α`; this is `α (m₀ - m₁)² / (2v)` for `0 ≤ α` and `0` for `α < 0`.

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
  · rw [renyiDiv_one, Real.klDiv_gaussianReal m₀ m₁ hv, one_mul]
  have hH := hellingerIntegral_gaussianReal α m₀ m₁ hv
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα₀ hα (by simp [hH, Real.exp_pos])
    (by simp [hH]), hH, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  congr 1
  field_simp [sub_ne_zero.mpr hα]

end TauCeti
