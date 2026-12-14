/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.InformationTheory.RenyiDivergence.Basic
import TauCeti.InformationTheory.Hellinger.Continuity
import TauCeti.InformationTheory.Hellinger.KullbackLeibler

/-!
# The limit of Rényi divergence as the order increases to one

The Rényi divergence of probability measures tends to their Kullback–Leibler divergence as
the order increases to one. The limit may be infinite.

Write `H α` for the Hellinger integral of order `α`. As `α` increases to one, the difference
quotient `(H α - 1) / (α - 1)` tends to the Kullback–Leibler divergence, by
`TauCeti.tendsto_hellingerIntegral_sub_one_div_nhdsLT_one`. Below order one
the Rényi divergence is at least this quotient, because `log x ≤ x - 1`. When the first measure
is not absolutely continuous with respect to the second, the Kullback–Leibler divergence is
infinite, so this lower bound gives the limit. When it is absolutely continuous, `H α` tends to
one, and `TauCeti.renyiDiv_eq_ofReal_dslope_mul` writes the Rényi divergence as the quotient
times the divided difference of the logarithm at one, which tends to one.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459, Theorem 5.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}

/-- For a nonzero finite Hellinger integral `H` of order `α`, the Rényi divergence is the
divided difference of the logarithm between `1` and `H`, times `(H - 1) / (α - 1)`. -/
theorem renyiDiv_eq_ofReal_dslope_mul {α : ℝ} (h₀ : hellingerIntegral α P Q ≠ 0)
    (htop : hellingerIntegral α P Q ≠ ∞) :
    renyiDiv α P Q = ENNReal.ofReal (dslope Real.log 1 (hellingerIntegral α P Q).toReal *
      (((hellingerIntegral α P Q).toReal - 1) / (α - 1))) := by
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top h₀ htop, mul_div_assoc', mul_comm]
  have h := sub_smul_dslope Real.log 1 (hellingerIntegral α P Q).toReal
  simp only [smul_eq_mul, Real.log_one, sub_zero] at h
  rw [h]

/-- Below order one, the Rényi divergence of finite measures is at least the difference
quotient at one of the Hellinger integral, because `log x ≤ x - 1`. -/
private theorem ofReal_hellingerIntegral_sub_one_div_le_renyiDiv
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ENNReal.ofReal (((hellingerIntegral α P Q).toReal - 1) / (α - 1)) ≤ renyiDiv α P Q := by
  by_cases h₀ : hellingerIntegral α P Q = 0
  · simp [renyiDiv_eq_top_of_hellingerIntegral_eq_zero h₀]
  have htop := (hellingerIntegral_lt_top (P := P) (Q := Q) hα0 hα1.le).ne
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top h₀ htop]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonpos_of_le (sub_neg.2 hα1).le
    (Real.log_le_sub_one_of_pos (ENNReal.toReal_pos h₀ htop)))

/-- When `P` is not absolutely continuous with respect to `Q`, the Rényi divergence of
probability measures tends to infinity as the order increases to one. -/
private theorem tendsto_renyiDiv_nhdsLT_one_of_not_absolutelyContinuous
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : ¬P ≪ Q) :
    Tendsto (fun α : ℝ ↦ renyiDiv α P Q) (𝓝[<] 1)
      (𝓝 (InformationTheory.klDiv P Q)) := by
  have h : Tendsto (fun α : ℝ ↦ ENNReal.ofReal (((hellingerIntegral α P Q).toReal - 1) / (α - 1)))
      (𝓝[<] 1) (𝓝 (InformationTheory.klDiv P Q)) := by
    simpa [Function.comp_def] using EReal.continuous_toENNReal.continuousAt.tendsto.comp
      (tendsto_hellingerIntegral_sub_one_div_nhdsLT_one (P := P) (Q := Q))
  rw [InformationTheory.klDiv_of_not_ac hPQ] at h ⊢
  refine tendsto_nhds_top_mono h ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with α hα
  exact ofReal_hellingerIntegral_sub_one_div_le_renyiDiv hα.1.le hα.2

/-- When `P ≪ Q`, the Rényi divergence of probability measures tends to their
Kullback–Leibler divergence as the order increases to one. -/
private theorem tendsto_renyiDiv_nhdsLT_one_of_absolutelyContinuous
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    Tendsto (fun α : ℝ ↦ renyiDiv α P Q) (𝓝[<] 1)
      (𝓝 (InformationTheory.klDiv P Q)) := by
  have hH : Tendsto (fun α : ℝ ↦ hellingerIntegral α P Q) (𝓝[<] 1) (𝓝 1) := by
    simpa [Measure.lintegral_rnDeriv hPQ] using
      tendsto_hellingerIntegral_nhdsLT_one (P := P) (Q := Q)
  have hdslope : Tendsto (fun α : ℝ ↦ dslope Real.log 1 (hellingerIntegral α P Q).toReal)
      (𝓝[<] 1) (𝓝 1) := by
    simpa [Function.comp_def, dslope_same, Real.deriv_log] using
      (continuousAt_dslope_same.mpr (Real.differentiableAt_log one_ne_zero)).tendsto.comp
        ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hH)
  have hprod := EReal.Tendsto.mul
    (continuous_coe_real_ereal.continuousAt.tendsto.comp hdslope)
    (tendsto_hellingerIntegral_sub_one_div_nhdsLT_one (P := P) (Q := Q))
    (Or.inl (by norm_num)) (Or.inl (by norm_num))
    (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
  have hlim : Tendsto (fun α : ℝ ↦ ENNReal.ofReal
      (dslope Real.log 1 (hellingerIntegral α P Q).toReal *
        (((hellingerIntegral α P Q).toReal - 1) / (α - 1)))) (𝓝[<] 1)
      (𝓝 (InformationTheory.klDiv P Q)) := by
    simpa [Function.comp_def, ← EReal.coe_mul] using
      EReal.continuous_toENNReal.continuousAt.tendsto.comp hprod
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hH.eventually (eventually_ne_nhds one_ne_zero)]
    with α hα h₀
  exact (renyiDiv_eq_ofReal_dslope_mul h₀ (hellingerIntegral_lt_top hα.1.le hα.2.le).ne).symm

/-- As the order increases to one, the Rényi divergence of probability measures tends to
their Kullback–Leibler divergence, including when that divergence is infinite. -/
theorem tendsto_renyiDiv_nhdsLT_one [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    Tendsto (fun α : ℝ ↦ renyiDiv α P Q) (𝓝[<] 1)
      (𝓝 (InformationTheory.klDiv P Q)) := by
  by_cases hPQ : P ≪ Q
  · exact tendsto_renyiDiv_nhdsLT_one_of_absolutelyContinuous hPQ
  · exact tendsto_renyiDiv_nhdsLT_one_of_not_absolutelyContinuous hPQ

end TauCeti
