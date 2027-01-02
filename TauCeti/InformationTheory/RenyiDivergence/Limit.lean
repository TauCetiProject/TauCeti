/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import TauCeti.InformationTheory.RenyiDivergence.Basic
import TauCeti.InformationTheory.Hellinger.Continuity
import TauCeti.InformationTheory.Hellinger.KullbackLeibler

/-!
# The limits of the Rényi divergence at the orders zero and one

The Rényi divergence of a finite measure `P` from a measure `Q` tends to its value at order one,
which for finite `Q ≠ 0` is the Kullback–Leibler divergence of the normalized measures, as the order
increases to one, if `P` is not zero. It tends to its value at order zero as the order decreases to
zero. The limits may be infinite.

Write `H α` for the Hellinger integral of order `α` of two probability measures. As `α`
increases to one, the difference quotient `(H α - 1) / (α - 1)` tends to the Kullback–Leibler
divergence, by `TauCeti.tendsto_hellingerIntegral_sub_one_div_nhdsLT_one`. Below order one the
Rényi divergence is at least this quotient, by
`TauCeti.ofReal_hellingerIntegral_sub_one_div_le_renyiDiv`. When the first measure is
not absolutely continuous with respect to the second, the Kullback–Leibler divergence is infinite,
so this lower bound gives the limit. When it is absolutely continuous, `H α` tends to
one, and `TauCeti.renyiDiv_eq_ofReal_dslope_mul` writes the Rényi divergence as the quotient
times the divided difference of the logarithm at one, which tends to one.

As `α` decreases to zero, `H α` tends to the mass for `Q` of the set where `dP/dQ > 0`, by
`TauCeti.tendsto_hellingerIntegral_nhdsGT_zero`, and `log (H α) / (α - 1)` to minus the logarithm
of this mass, taken in the extended sense: the limit is `∞` if the mass is zero.

## Main results

* `MeasureTheory.Measure.tendsto_renyiDiv_nhdsLT_one`: `D_α(P ‖ Q) → D_1(P ‖ Q)` as `α` increases
  to one, for finite `P ≠ 0`.
* `MeasureTheory.Measure.tendsto_renyiDiv_nhdsGT_zero`: `D_α(P ‖ Q) → D_0(P ‖ Q)` as `α` decreases
  to zero, for finite `P`.
* `MeasureTheory.Measure.renyiDiv_eq_of_forall_ne_one`: an identity for the divergence at the
  positive orders other than one extends to the orders zero and one, for finite `P ≠ 0`.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459, Theorem 4 and Theorem 5.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}

/-- For probability measures and a nonzero finite Hellinger integral `H` of order `α ≠ 0, 1`, the
Rényi divergence is `ENNReal.ofReal` of the divided difference of the logarithm between `1` and `H`,
times `(H - 1) / (α - 1)`. For `α < 0` this product can be negative, and is then replaced by `0`. -/
theorem renyiDiv_eq_ofReal_dslope_mul [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {α : ℝ}
    (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (h₀ : hellingerIntegral α P Q ≠ 0)
    (htop : hellingerIntegral α P Q ≠ ∞) :
    renyiDiv α P Q = ENNReal.ofReal (dslope Real.log 1 (hellingerIntegral α P Q).toReal *
      (((hellingerIntegral α P Q).toReal - 1) / (α - 1))) := by
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα₀ hα₁ h₀ htop, mul_div_assoc', mul_comm]
  have h := sub_smul_dslope Real.log 1 (hellingerIntegral α P Q).toReal
  simp only [smul_eq_mul, Real.log_one, sub_zero] at h
  rw [h]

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
  exact ofReal_hellingerIntegral_sub_one_div_le_renyiDiv hα.2.le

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
  exact (renyiDiv_eq_ofReal_dslope_mul hα.1.ne' hα.2.ne h₀
    (hellingerIntegral_lt_top hα.1.le hα.2.le).ne).symm

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- As the order increases to one, the Rényi divergence of a finite measure `P ≠ 0` from `Q` tends
to the divergence of order one, including when the latter is infinite (van Erven and Harremoës,
Theorem 5). For probability measures the limit is `klDiv P Q`, by `renyiDiv_one`. For `P = 0` and a
nonzero finite measure `Q` the divergence is `1` at order one and `∞` at every other order. -/
theorem tendsto_renyiDiv_nhdsLT_one (P Q : Measure X) [IsFiniteMeasure P] [NeZero P] :
    Tendsto (fun α : ℝ ↦ renyiDiv α P Q) (𝓝[<] 1) (𝓝 (renyiDiv 1 P Q)) := by
  rcases P.forall_renyiDiv_eq_top_or_exists_isProbabilityMeasure Q with h | ⟨P', Q', _, _, h⟩
  · simp only [h]
    exact tendsto_const_nhds
  simp only [h, renyiDiv_one]
  by_cases hPQ : P' ≪ Q'
  · exact tendsto_renyiDiv_nhdsLT_one_of_absolutelyContinuous hPQ
  · exact tendsto_renyiDiv_nhdsLT_one_of_not_absolutelyContinuous hPQ

/-- As the order decreases to zero, the Rényi divergence of a finite measure `P` from `Q` tends to
the divergence of order zero, including when the latter is infinite (van Erven and Harremoës,
Theorem 4). -/
theorem tendsto_renyiDiv_nhdsGT_zero (P Q : Measure X) [IsFiniteMeasure P] :
    Tendsto (fun α : ℝ ↦ renyiDiv α P Q) (𝓝[>] 0) (𝓝 (renyiDiv 0 P Q)) := by
  rcases eq_zero_or_neZero P with rfl | hP
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
    rw [renyiDiv_zero_measure_left zero_lt_one.ne, renyiDiv_zero_measure_left hα.2.ne]
  rcases P.forall_renyiDiv_eq_top_or_exists_isProbabilityMeasure Q with h | ⟨P', Q', _, _, h⟩
  · simp only [h]
    exact tendsto_const_nhds
  simp only [h]
  -- The coefficient `(α - 1)⁻¹` of the extended logarithm tends to `-1`.
  have hcoeff : Tendsto (fun α : ℝ ↦ (((α - 1)⁻¹ : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 ((-1 : ℝ) : EReal)) := by
    refine continuous_coe_real_ereal.continuousAt.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    have h : Tendsto (fun α : ℝ ↦ α - 1) (𝓝 0) (𝓝 (-1)) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).sub_const 1
    simpa using h.inv₀ (by norm_num : (-1 : ℝ) ≠ 0)
  have hlog := ENNReal.continuous_log.continuousAt.tendsto.comp
    (tendsto_hellingerIntegral_nhdsGT_zero (P := P') (Q := Q'))
  have hprod := EReal.Tendsto.mul hcoeff hlog
    (Or.inl (by norm_num)) (Or.inl (by norm_num))
    (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
  have hlim := EReal.continuous_toENNReal.continuousAt.tendsto.comp hprod
  rw [EReal.coe_neg, EReal.coe_one, neg_one_mul, ← renyiDiv_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
  exact (renyiDiv_eq_toENNReal_inv_mul_log hα.1 hα.2.ne).symm

/-- To identify the Rényi divergence of a finite measure `P ≠ 0` from `Q` at every order `α ≥ 0`, it
suffices to identify it at the positive orders other than `1`, with a function of the order that
tends to its values at `0` and `1`. -/
theorem renyiDiv_eq_of_forall_ne_one (P Q : Measure X) [IsFiniteMeasure P] [NeZero P]
    {f : ℝ → ℝ≥0∞} (h₀ : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) (h₁ : Tendsto f (𝓝[<] 1) (𝓝 (f 1)))
    (h : ∀ β, 0 < β → β ≠ 1 → renyiDiv β P Q = f β) {α : ℝ} (hα : 0 ≤ α) :
    renyiDiv α P Q = f α := by
  rcases hα.eq_or_lt with rfl | hα₀
  · refine tendsto_nhds_unique (P.tendsto_renyiDiv_nhdsGT_zero Q) (h₀.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ using (h β hβ.1 hβ.2.ne).symm
  rcases eq_or_ne α 1 with rfl | hα₁
  · refine tendsto_nhds_unique (P.tendsto_renyiDiv_nhdsLT_one Q) (h₁.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with β hβ using (h β hβ.1 hβ.2.ne).symm
  · exact h α hα₀ hα₁

end MeasureTheory.Measure
