/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.InformationTheory.RenyiDivergence.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic
import TauCeti.InformationTheory.DifferentialEntropy.Laplace
import TauCeti.Probability.Distributions.Gaussian.PDF

/-!
# Rényi divergence of a Laplace law from a Gaussian law

Above order `1`, the Rényi divergence of any Laplace law from any Gaussian law is `∞`. The tails
of a Laplace density decay exponentially and those of a nondegenerate Gaussian density faster, so
for `α > 1` the integrand `p^α q^(1-α)` of the Hellinger integral tends to `∞`.

The relative entropy of a Laplace law from a Gaussian law of nonzero variance is nevertheless
finite (`TauCeti.Probability.klDiv_laplaceMeasure_gaussianReal`). So such a pair shows that the
convergence of the Rényi divergence to the relative entropy as the order decreases to `1` needs a
finiteness assumption at some order above `1`.

## Main results

* `TauCeti.hellingerIntegral_laplaceMeasure_gaussianReal_eq_top`: the Hellinger integral of order
  `α > 1` of a Laplace law and a Gaussian law is `∞`.
* `TauCeti.renyiDiv_laplaceMeasure_gaussianReal_eq_top`: so is their Rényi divergence.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459: the example after Theorem 5, p. 6,
  which they credit to F. Liese and I. Vajda.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace TauCeti

/-- The Hellinger integral of order `α > 1` of a Laplace law of positive scale and a Gaussian law
is `∞`. At variance `0`, where the Gaussian law is a Dirac mass, this holds because the Laplace law
is not absolutely continuous with respect to it. -/
theorem hellingerIntegral_laplaceMeasure_gaussianReal_eq_top {α b : ℝ} (hα : 1 < α) (hb : 0 < b)
    (μ m : ℝ) (v : ℝ≥0) :
    hellingerIntegral α (laplaceMeasure μ b) (gaussianReal m v) = ∞ := by
  have := isProbabilityMeasure_laplaceMeasure hb μ
  rcases eq_or_ne v 0 with rfl | hv
  · refine hellingerIntegral_eq_top_of_not_absolutelyContinuous hα fun h ↦ ?_
    rw [gaussianReal_zero_var] at h
    have hs : laplaceMeasure μ b ⟂ₘ Measure.dirac m :=
      laplaceMeasure_eq_withDensity μ b ▸ (mutuallySingular_dirac m _).symm
    exact IsProbabilityMeasure.ne_zero _
      (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular h hs)
  · -- The logarithm of the integrand is a quadratic in `x` with positive leading coefficient.
    have hlarge : ∀ᶠ x in atTop, μ ≤ x ∧
        0 ≤ α * (-Real.log (2 * b) - (x - μ) / b) +
          (1 - α) * (-Real.log (2 * π * v) / 2 - (x - m) ^ 2 / (2 * v)) := by
      have hc : 0 < (α - 1) / (2 * v) := div_pos (sub_pos.2 hα) (by positivity)
      have hlin : Tendsto (fun x : ℝ ↦ x - m) atTop atTop := by
        simpa only [sub_eq_add_neg, id_eq] using
          tendsto_atTop_add_const_right atTop (-m) tendsto_id
      have hquad := tendsto_atTop_add_const_right atTop
        (-Real.log (2 * b) * α - α * (m - μ) / b - Real.log (2 * π * v) / 2 * (1 - α))
        (hlin.atTop_mul_atTop₀
          (tendsto_atTop_add_const_right _ (-(α / b)) (hlin.const_mul_atTop hc)))
      refine (eventually_ge_atTop μ).and
        ((hquad.congr fun x ↦ ?_).eventually_ge_atTop 0)
      ring
    obtain ⟨R, hR⟩ := eventually_atTop.1 hlarge
    rw [hellingerIntegral_eq_lintegral_of_eq_withDensity (laplaceMeasure_eq_withDensity μ b)
      (gaussianReal_of_var_ne_zero m hv) (measurable_laplacePDF μ b).aemeasurable
      (measurable_gaussianPDF m v).aemeasurable, ← top_le_iff]
    calc ∞ = ∫⁻ _ in Set.Ioi R, 1 := by simp
      _ ≤ ∫⁻ x in Set.Ioi R, laplacePDF μ b x ^ α * gaussianPDF m v x ^ (1 - α) := by
        refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
        obtain ⟨hμx, hx⟩ := hR x (le_of_lt hx)
        have hp := laplacePDFReal_pos hb μ x
        have hq := gaussianPDFReal_pos m v x hv
        have hlogp : Real.log (laplacePDFReal μ b x) = -Real.log (2 * b) - (x - μ) / b := by
          rw [laplacePDFReal_of_pos hb, Real.log_mul (by positivity) (Real.exp_ne_zero _),
            Real.log_inv, Real.log_exp, abs_of_nonneg (sub_nonneg.2 hμx), neg_div,
            ← sub_eq_add_neg]
        have hpα := Real.rpow_pos_of_pos hp α
        have hqα := Real.rpow_pos_of_pos hq (1 - α)
        have hpq : 1 ≤ laplacePDFReal μ b x ^ α * gaussianPDFReal m v x ^ (1 - α) := by
          rwa [← Real.log_nonneg_iff (mul_pos hpα hqα), Real.log_mul hpα.ne' hqα.ne',
            Real.log_rpow hp, Real.log_rpow hq, hlogp, log_gaussianPDFReal]
        rw [laplacePDF_eq_ofReal, gaussianPDF, ENNReal.ofReal_rpow_of_pos hp,
          ENNReal.ofReal_rpow_of_pos hq, ← ENNReal.ofReal_mul hpα.le]
        exact ENNReal.one_le_ofReal.2 hpq
      _ ≤ _ := setLIntegral_le_lintegral _ _

/-- The Rényi divergence of order `α > 1` of a Laplace law from a Gaussian law is `∞`, although for
a positive scale and a nonzero variance their relative entropy is finite. At a scale `b ≤ 0`, where
`laplaceMeasure μ b` is the zero measure, the value is `∞` too. -/
theorem renyiDiv_laplaceMeasure_gaussianReal_eq_top {α : ℝ} (hα : 1 < α) (μ b m : ℝ) (v : ℝ≥0) :
    renyiDiv α (laplaceMeasure μ b) (gaussianReal m v) = ∞ := by
  rcases le_or_gt b 0 with hb | hb
  · rw [laplaceMeasure_of_nonpos hb]
    exact renyiDiv_eq_top_of_mutuallySingular (zero_lt_one.trans hα) hα.ne'
      Measure.MutuallySingular.zero_left
  · exact renyiDiv_eq_top_of_hellingerIntegral_eq_top
      (hellingerIntegral_laplaceMeasure_gaussianReal_eq_top hα hb μ m v)

-- For the Laplace law of density `exp (-2 |x|)` and `N(0, 1)`, the relative entropy is
-- `log √(2π) - 3/4`, but the limit of the Rényi divergence as the order decreases to `1` is `∞`.
example : klDiv (laplaceMeasure 0 2⁻¹) (gaussianReal 0 1) =
      ENNReal.ofReal (Real.log (2 * π) / 2 - 3 / 4) ∧
    Tendsto (fun α ↦ renyiDiv α (laplaceMeasure 0 2⁻¹) (gaussianReal 0 1)) (𝓝[>] 1) (𝓝 ∞) := by
  have hb : (0 : ℝ) < 2⁻¹ := by norm_num
  refine ⟨?_, tendsto_const_nhds.congr' <| eventually_mem_nhdsWithin.mono fun α hα ↦
    (renyiDiv_laplaceMeasure_gaussianReal_eq_top hα 0 2⁻¹ 0 1).symm⟩
  have h := klDiv_laplaceMeasure_gaussianReal hb 0 0 (one_ne_zero (α := ℝ≥0))
  have hval : Real.log (2 * π * (1 : ℝ≥0)) / 2 + (2 * 2⁻¹ ^ 2 + (0 - 0) ^ 2) / (2 * (1 : ℝ≥0)) -
      (1 + Real.log (2 * 2⁻¹)) = Real.log (2 * π) / 2 - 3 / 4 := by
    norm_num
    ring
  rw [hval] at h
  rw [← EReal.coe_ennreal_eq_coe_ennreal_iff, h, EReal.coe_ennreal_ofReal,
    max_eq_left (EReal.coe_nonneg.1 (h ▸ EReal.coe_ennreal_nonneg _))]

end TauCeti
