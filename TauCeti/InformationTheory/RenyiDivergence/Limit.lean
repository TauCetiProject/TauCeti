/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.InformationTheory.Hellinger.Continuity
public import TauCeti.InformationTheory.RenyiDivergence.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.RenyiEntropy

/-!
# The limit of Rényi divergence as the order increases to one

The Rényi divergence of probability measures tends to their Kullback–Leibler divergence as
the order increases to one. The limit may be infinite.

The Hellinger integral tends to the mass of the absolutely continuous part, strictly less
than one. Any bounded sequence of Rényi divergences along orders approaching one would
instead force the Hellinger integrals to approach at least one. When the first measure is
absolutely continuous with respect to the second, the normalized difference of the Hellinger
integral from one has the same limit, by
`TauCeti.tendsto_mul_renyiEntropy_add_measureReal_univ_nhds_boltzmannEntropy`. The divided
difference of the logarithm at one tends to one and supplies the remaining factor.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459, Theorem 5.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}

/-- When `P` is not absolutely continuous with respect to `Q`, the Rényi divergence of
probability measures tends to infinity as the order increases to one. -/
private theorem tendsto_renyiDiv_nhdsLT_one_of_not_absolutelyContinuous
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : ¬P ≪ Q) :
    Tendsto (fun α : ℝ ↦ renyiDiv α P Q) (𝓝[<] 1)
      (𝓝 (InformationTheory.klDiv P Q)) := by
  rw [InformationTheory.klDiv_of_not_ac hPQ]
  have hmass : ∫⁻ x, P.rnDeriv Q x ∂Q < 1 := by
    refine lt_of_le_of_ne (by simpa using Measure.lintegral_rnDeriv_le (μ := P) (ν := Q)) ?_
    intro h
    apply hPQ
    have heq : Q.withDensity (P.rnDeriv Q) = P :=
      Measure.eq_of_le_of_measure_univ_eq (Measure.withDensity_rnDeriv_le P Q) (by
        simpa [withDensity_apply] using h)
    exact heq ▸ withDensity_absolutelyContinuous Q (P.rnDeriv Q)
  refine ENNReal.tendsto_nhds_top fun n ↦ ?_
  have hexp : Tendsto (fun α : ℝ ↦ ENNReal.ofReal (Real.exp ((α - 1) * n)))
      (𝓝[<] 1) (𝓝 1) := by
    have hc : Continuous (fun α : ℝ ↦ ENNReal.ofReal (Real.exp ((α - 1) * n))) := by
      exact ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1) (a := 1))
  have hsmall := (tendsto_hellingerIntegral_nhdsLT_one P Q).eventually_lt hexp hmass
  filter_upwards [hsmall, (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1)] with α hsmall hα0 hα1
  by_contra! hbound
  have hfinite : renyiDiv α P Q ≠ ∞ := (hbound.trans_lt (by finiteness)).ne
  have hreal : (renyiDiv α P Q).toReal ≤ n := by
    simpa using ENNReal.toReal_mono (by finiteness) hbound
  have hge : ENNReal.ofReal (Real.exp ((α - 1) * n)) ≤ hellingerIntegral α P Q := by
    rw [hellingerIntegral_eq_ofReal_exp hα0.le hfinite]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hreal (sub_nonpos.mpr hα1.le)))
  exact hsmall.not_ge hge

private theorem tendsto_mul_one_sub_hellingerIntegral
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    Tendsto (fun N : ℝ ↦ ((N * (1 - (hellingerIntegral (1 - N⁻¹) P Q).toReal) : ℝ) : EReal))
      atTop (𝓝 (InformationTheory.klDiv P Q : EReal)) := by
  have h := tendsto_mul_renyiEntropy_add_measureReal_univ_nhds_boltzmannEntropy
    (m := Q) (μ := P) (A := univ) (by simp) (by finiteness)
  rw [← klDiv_eq_boltzmannEntropy_of_measure_univ_eq (by simp)] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with N hN
  have hα0 : 0 < 1 - N⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hN)
  have hα1 : 1 - N⁻¹ < 1 := sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans hN))
  have hfinite := (hellingerIntegral_lt_top (P := P) (Q := Q) hα0.le hα1.le).ne
  have heq : renyiEntropy N Q P = -((hellingerIntegral (1 - N⁻¹) P Q).toReal : EReal) := by
    rw [renyiEntropy_eq_neg_lintegral_rpow hN,
      ← hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inl hα1), EReal.coe_ennreal_toReal hfinite]
  rw [heq, probReal_univ]
  norm_cast
  ring

private theorem renyiDiv_one_sub_inv_eq_dslope_mul
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {N : ℝ} (hN : 1 < N)
    (h0 : hellingerIntegral (1 - N⁻¹) P Q ≠ 0) :
    renyiDiv (1 - N⁻¹) P Q = ENNReal.ofReal
      (dslope Real.log 1 (hellingerIntegral (1 - N⁻¹) P Q).toReal *
        (N * (1 - (hellingerIntegral (1 - N⁻¹) P Q).toReal))) := by
  have hα0 : 0 < 1 - N⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hN)
  have hα1 : 1 - N⁻¹ < 1 := sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans hN))
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top h0
    (hellingerIntegral_lt_top hα0.le hα1.le).ne]
  congr 1
  have h := sub_smul_dslope Real.log 1 (hellingerIntegral (1 - N⁻¹) P Q).toReal
  simp only [smul_eq_mul, Real.log_one, sub_zero] at h
  rw [← h]
  field_simp
  ring

private theorem tendsto_renyiDiv_one_sub_inv_of_absolutelyContinuous
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    Tendsto (fun N : ℝ ↦ renyiDiv (1 - N⁻¹) P Q) atTop
      (𝓝 (InformationTheory.klDiv P Q)) := by
  have horder : Tendsto (fun N : ℝ ↦ 1 - N⁻¹) atTop (𝓝[<] 1) := by
    have hinv : Tendsto (fun N : ℝ ↦ N⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hinv.const_sub 1, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    exact sub_lt_self _ (inv_pos.mpr hN)
  have hH : Tendsto (fun N : ℝ ↦ hellingerIntegral (1 - N⁻¹) P Q) atTop (𝓝 1) := by
    simpa [Function.comp_def, Measure.lintegral_rnDeriv hPQ] using
      (tendsto_hellingerIntegral_nhdsLT_one P Q).comp horder
  have hreal : Tendsto (fun N : ℝ ↦ (hellingerIntegral (1 - N⁻¹) P Q).toReal) atTop (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hH
  have hdslope : Tendsto (fun N : ℝ ↦ dslope Real.log 1
      (hellingerIntegral (1 - N⁻¹) P Q).toReal) atTop (𝓝 1) := by
    simpa [Function.comp_def, dslope_same, Real.deriv_log] using
      (continuousAt_dslope_same.mpr (Real.differentiableAt_log one_ne_zero)).tendsto.comp hreal
  have hprod := EReal.Tendsto.mul
    (continuous_coe_real_ereal.continuousAt.tendsto.comp hdslope)
    (tendsto_mul_one_sub_hellingerIntegral (P := P) (Q := Q))
    (Or.inl (by norm_num)) (Or.inl (by norm_num))
    (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
  have hlim : Tendsto (fun N : ℝ ↦ ENNReal.ofReal
      (dslope Real.log 1 (hellingerIntegral (1 - N⁻¹) P Q).toReal *
        (N * (1 - (hellingerIntegral (1 - N⁻¹) P Q).toReal)))) atTop
      (𝓝 (InformationTheory.klDiv P Q)) := by
    simpa [Function.comp_def, ← EReal.coe_mul] using
      EReal.continuous_toENNReal.continuousAt.tendsto.comp hprod
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hH.eventually (eventually_ne_nhds one_ne_zero)]
    with N hN h0
  exact (renyiDiv_one_sub_inv_eq_dslope_mul hN h0).symm

/-- As the order increases to one, the Rényi divergence of probability measures tends to
their Kullback–Leibler divergence, including when that divergence is infinite. -/
theorem tendsto_renyiDiv_nhdsLT_one [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    Tendsto (fun α : ℝ ↦ renyiDiv α P Q) (𝓝[<] 1)
      (𝓝 (InformationTheory.klDiv P Q)) := by
  by_cases hPQ : P ≪ Q
  · have hN : Tendsto (fun α : ℝ ↦ (1 - α)⁻¹) (𝓝[<] 1) atTop := by
      apply tendsto_inv_nhdsGT_zero.comp
      have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[<] 1) (𝓝 1) := continuousWithinAt_id.tendsto
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hid.const_sub 1, ?_⟩
      filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1)] with α hα
      exact sub_pos.mpr hα
    simpa [Function.comp_def] using
      (tendsto_renyiDiv_one_sub_inv_of_absolutelyContinuous hPQ).comp hN
  · exact tendsto_renyiDiv_nhdsLT_one_of_not_absolutelyContinuous hPQ

end TauCeti
