/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import TauCeti.InformationTheory.RenyiDivergence.Basic
import TauCeti.InformationTheory.Hellinger.Continuity
import TauCeti.InformationTheory.Hellinger.KullbackLeibler

/-!
# The limits of the Rényi divergence at the orders zero and one

The Rényi divergence of finite measures tends to its value at order one, the Kullback–Leibler
divergence of the normalized measures, as the order increases to one, if the first measure is not
zero. It tends to its value at order zero as the order decreases to zero. The limits may be
infinite.

Write `H α` for the Hellinger integral of order `α` of two probability measures. As `α`
increases to one, the difference quotient `(H α - 1) / (α - 1)` tends to the Kullback–Leibler
divergence, by `TauCeti.tendsto_hellingerIntegral_sub_one_div_nhdsLT_one`. Below order one the
Rényi divergence is at least this quotient, because `log x ≤ x - 1`. When the first measure is
not absolutely continuous with respect to the second, the Kullback–Leibler divergence is infinite,
so this lower bound gives the limit. When it is absolutely continuous, `H α` tends to
one, and `TauCeti.renyiDiv_eq_ofReal_dslope_mul` writes the Rényi divergence as the quotient
times the divided difference of the logarithm at one, which tends to one.

As `α` decreases to zero, `H α` tends to the mass for `Q` of the set where `dP/dQ > 0`, by
`TauCeti.tendsto_hellingerIntegral_nhdsGT_zero`, and `log (H α) / (α - 1)` to minus the logarithm
of this mass.

The two limits extend to the orders zero and one what is known at the orders between them. An
example is `TauCeti.renyiDiv_cond`: the divergence of a conditional law `Q[|A]` from a
probability measure `Q` is `-log Q(A)` for every order `α ≥ 0`.

## Main results

* `TauCeti.tendsto_renyiDiv_nhdsLT_one`: `D_α(P ‖ Q) → D_1(P ‖ Q)` as `α` increases to one.
* `TauCeti.tendsto_renyiDiv_nhdsGT_zero`: `D_α(P ‖ Q) → D_0(P ‖ Q)` as `α` decreases to zero.
* `TauCeti.renyiDiv_cond`: the divergence of a conditional law.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459, Example 1, Theorem 4 and Theorem 5.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}

/-- For probability measures and a nonzero finite Hellinger integral `H` of order `α ≠ 0, 1`, the
Rényi divergence is the divided difference of the logarithm between `1` and `H`, times
`(H - 1) / (α - 1)`. -/
theorem renyiDiv_eq_ofReal_dslope_mul [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {α : ℝ}
    (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (h₀ : hellingerIntegral α P Q ≠ 0)
    (htop : hellingerIntegral α P Q ≠ ∞) :
    renyiDiv α P Q = ENNReal.ofReal (dslope Real.log 1 (hellingerIntegral α P Q).toReal *
      (((hellingerIntegral α P Q).toReal - 1) / (α - 1))) := by
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα₀ hα₁ h₀ htop, mul_div_assoc', mul_comm]
  have h := sub_smul_dslope Real.log 1 (hellingerIntegral α P Q).toReal
  simp only [smul_eq_mul, Real.log_one, sub_zero] at h
  rw [h]

/-- Below order one, the Rényi divergence of probability measures is at least the difference
quotient at one of the Hellinger integral, because `log x ≤ x - 1`. -/
private theorem ofReal_hellingerIntegral_sub_one_div_le_renyiDiv
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ENNReal.ofReal (((hellingerIntegral α P Q).toReal - 1) / (α - 1)) ≤ renyiDiv α P Q := by
  by_cases h₀ : hellingerIntegral α P Q = 0
  · simp [(renyiDiv_eq_top_iff hα0.ne' hα1.ne).mpr (.inl h₀)]
  have htop := (hellingerIntegral_lt_top (P := P) (Q := Q) hα0.le hα1.le).ne
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα0.ne' hα1.ne h₀ htop]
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
  exact ofReal_hellingerIntegral_sub_one_div_le_renyiDiv hα.1 hα.2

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

/-- As the order increases to one, the Rényi divergence of finite measures with `P ≠ 0` tends to the
divergence of order one, including when the latter is infinite (van Erven and Harremoës,
Theorem 5). For probability measures the limit is `klDiv P Q`, by `renyiDiv_one`. For `P = 0` and
`Q ≠ 0` the divergence is `1` at order one and `∞` at every other order. -/
theorem tendsto_renyiDiv_nhdsLT_one (P Q : Measure X) [IsFiniteMeasure P] [NeZero P]
    [IsFiniteMeasure Q] :
    Tendsto (fun α : ℝ ↦ renyiDiv α P Q) (𝓝[<] 1) (𝓝 (renyiDiv 1 P Q)) := by
  rcases eq_zero_or_neZero Q with rfl | hQ
  · simp
  simp only [← renyiDiv_inv_measure_univ_smul _ P Q, renyiDiv_one]
  by_cases hPQ : (P univ)⁻¹ • P ≪ (Q univ)⁻¹ • Q
  · exact tendsto_renyiDiv_nhdsLT_one_of_absolutelyContinuous hPQ
  · exact tendsto_renyiDiv_nhdsLT_one_of_not_absolutelyContinuous hPQ

/-- As the order decreases to zero, the Rényi divergence of finite measures tends to the
divergence of order zero, including when the latter is infinite (van Erven and Harremoës,
Theorem 4). -/
theorem tendsto_renyiDiv_nhdsGT_zero (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    Tendsto (fun α : ℝ ↦ renyiDiv α P Q) (𝓝[>] 0) (𝓝 (renyiDiv 0 P Q)) := by
  by_cases hPQ : P ⟂ₘ Q
  · -- All the divergences of orders in `[0, 1)` are infinite.
    rw [(renyiDiv_eq_top_iff_mutuallySingular le_rfl zero_lt_one).mpr hPQ]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
    exact ((renyiDiv_eq_top_iff_mutuallySingular hα.1.le hα.2).mpr hPQ).symm
  have hP : NeZero P := ⟨fun h ↦ hPQ (h ▸ .zero_left)⟩
  have hQ : NeZero Q := ⟨fun h ↦ hPQ (h ▸ .zero_right)⟩
  -- Reduce to probability measures.
  simp only [← renyiDiv_inv_measure_univ_smul _ P Q]
  replace hPQ : ¬(P univ)⁻¹ • P ⟂ₘ (Q univ)⁻¹ • Q := by
    rwa [← renyiDiv_eq_top_iff_mutuallySingular le_rfl zero_lt_one, renyiDiv_inv_measure_univ_smul,
      renyiDiv_eq_top_iff_mutuallySingular le_rfl zero_lt_one]
  generalize hP' : (P univ)⁻¹ • P = P' at hPQ ⊢
  generalize hQ' : (Q univ)⁻¹ • Q = Q' at hPQ ⊢
  have : IsProbabilityMeasure P' := hP' ▸ inferInstance
  have : IsProbabilityMeasure Q' := hQ' ▸ inferInstance
  set m := Q' {x | 0 < P'.rnDeriv Q' x} with hm
  have hm₀ : m ≠ 0 := fun h ↦ hPQ <|
    (renyiDiv_eq_top_iff_mutuallySingular le_rfl zero_lt_one).mp (by simp [renyiDiv_zero, ← hm, h])
  have hmtop : m ≠ ∞ := measure_ne_top _ _
  have hlog : Tendsto (fun α : ℝ ↦ Real.log (hellingerIntegral α P' Q').toReal / (α - 1)) (𝓝[>] 0)
      (𝓝 (-Real.log m.toReal)) := by
    have hH := (Real.continuousAt_log (ENNReal.toReal_pos hm₀ hmtop).ne').tendsto.comp
      ((ENNReal.tendsto_toReal hmtop).comp
        (tendsto_hellingerIntegral_nhdsGT_zero (P := P') (Q := Q')))
    have hα : Tendsto (fun α : ℝ ↦ α - 1) (𝓝[>] 0) (𝓝 (0 - 1)) :=
      ((continuous_id.sub continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa [Function.comp_def, Pi.div_def, div_neg] using hH.div hα (by norm_num)
  rw [renyiDiv_zero, ← hm, ENNReal.log_pos_real hm₀ hmtop, ← EReal.coe_neg,
    EReal.real_coe_toENNReal]
  refine (ENNReal.tendsto_ofReal hlog).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
  exact (renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα.1.ne' hα.2.ne
    (hellingerIntegral_ne_zero_of_not_mutuallySingular hPQ α)
    (hellingerIntegral_lt_top hα.1.le hα.2.le).ne).symm

/-- The Rényi divergence of the conditional law `Q[|A]` from a finite measure `Q` is
`-log (Q(A) / Q(X))` for every order `α ≥ 0`, when `A` is measurable with `Q(A) ≠ 0`. For a
probability measure `Q` it is `-log Q(A)`. -/
theorem renyiDiv_cond [IsFiniteMeasure Q] {A : Set X} (hA : MeasurableSet A) (hQA : Q A ≠ 0)
    {α : ℝ} (hα : 0 ≤ α) :
    renyiDiv α Q[|A] Q = ENNReal.ofReal (-Real.log (Q.real A / Q.real univ)) := by
  have hQA' : Q A ≠ ∞ := measure_ne_top Q A
  have hQ : Q univ ≠ 0 := fun h ↦ hQA (measure_mono_null (subset_univ A) h)
  have : NeZero Q := ⟨fun h ↦ hQ (by simp [h])⟩
  have : IsProbabilityMeasure Q[|A] := ProbabilityTheory.cond_isProbabilityMeasure hQA
  -- At the orders `α ≠ 0, 1` the Hellinger integral is `Q(A)^(1-α)`.
  have key {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
      renyiDiv α Q[|A] Q = ENNReal.ofReal (-Real.log (Q.real A / Q.real univ)) := by
    have hH := hellingerIntegral_cond hA hQA hα₀
    rw [renyiDiv_eq_ofReal_log_sub_div hα₀.ne' hα₁
      (hH ▸ (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hQA) hQA').ne')
      (hH ▸ ENNReal.rpow_ne_top_of_ne_zero hQA hQA'), hH, probReal_univ, Real.log_one,
      ← ENNReal.toReal_rpow, Real.log_rpow (ENNReal.toReal_pos hQA hQA'), measureReal_def,
      measureReal_def, Real.log_div (ENNReal.toReal_pos hQA hQA').ne'
        (ENNReal.toReal_pos hQ (measure_ne_top Q univ)).ne']
    congr 1
    field_simp [sub_ne_zero.mpr hα₁]
    ring
  rcases hα.eq_or_lt with rfl | hα₀
  · refine tendsto_nhds_unique (tendsto_renyiDiv_nhdsGT_zero Q[|A] Q)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ using (key hβ.1 hβ.2.ne).symm
  rcases eq_or_ne α 1 with rfl | hα₁
  · refine tendsto_nhds_unique (tendsto_renyiDiv_nhdsLT_one Q[|A] Q)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with β hβ using (key hβ.1 hβ.2.ne).symm
  · exact key hα₀ hα₁

end TauCeti
