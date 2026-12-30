/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.Probability.Moments.Basic
public import TauCeti.InformationTheory.Hellinger.Integral
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.MeasureTheory.Integral.Lebesgue.Rpow.ContinuousOn

/-!
# Regularity of the Hellinger integral in the order

For σ-finite measures `P` and `Q`, the Hellinger integral `H α = ∫⁻ p ^ α q ^ (1 - α)` is studied
as a function of the order `α`. It is continuous on the set of positive orders at which it is
finite, up to the end points that belong to this set, except at the order `1` when `P` is not
absolutely continuous with respect to `Q`. In the interior of the set of real orders at which it is
finite it is analytic, with derivative `∫ (dP/dQ) ^ α log (dP/dQ) dQ`.

The interior statements come from the formula
`H α = ∫ exp (α log (dP/dQ)) dQ`, with the integral over `{dP/dQ ≠ 0}`: the Hellinger integral is
the moment generating function of the log-likelihood ratio under the restriction of `Q` to this set.

## Main results

* `TauCeti.continuousOn_hellingerIntegral`: continuity in the order.
* `TauCeti.toReal_hellingerIntegral_eq_mgf`: the Hellinger integral as a moment generating function.
* `TauCeti.analyticAt_toReal_hellingerIntegral`, `TauCeti.hasDerivAt_toReal_hellingerIntegral`:
  analyticity in the order, and the derivative.
* `TauCeti.Ioo_subset_interior_hellingerIntegral_ne_top`: for finite measures these apply to all
  orders in `(0, 1)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X} {α : ℝ}

section SigmaFinite

variable [SigmaFinite P] [SigmaFinite Q]

/-- The Hellinger integral is a continuous function of the order on the set of positive orders at
which it is finite, the order `1` being excluded unless `P ≪ Q`. If `Q` is finite, the left limit
at `1` is the mass of the part of `P` absolutely continuous with respect to `Q`
(`TauCeti.tendsto_hellingerIntegral_nhdsLT_one`), while the value at `1` is the mass of `P`. -/
theorem continuousOn_hellingerIntegral :
    ContinuousOn (fun α : ℝ ↦ hellingerIntegral α P Q)
      {α : ℝ | 0 < α ∧ (α ≠ 1 ∨ P ≪ Q) ∧ hellingerIntegral α P Q ≠ ∞} := by
  have heq : EqOn (fun α : ℝ ↦ hellingerIntegral α P Q) (fun α ↦ ∫⁻ x, P.rnDeriv Q x ^ α ∂Q)
      {α : ℝ | 0 < α ∧ (α ≠ 1 ∨ P ≪ Q) ∧ hellingerIntegral α P Q ≠ ∞} := by
    rintro α ⟨-, h, hfin⟩
    refine hellingerIntegral_eq_lintegral_rnDeriv_rpow ?_
    by_contra! hn
    exact hfin (hellingerIntegral_eq_top_of_not_absolutelyContinuous
      (hn.1.lt_of_ne' (h.resolve_right hn.2)) hn.2)
  refine ContinuousOn.congr ?_ heq
  exact (continuousOn_lintegral_rpow (P.measurable_rnDeriv Q).aemeasurable).mono
    fun α hα ↦ ⟨hα.1, (heq hα).symm.trans_ne hα.2.2⟩

/-- In the interior of the set of orders at which the Hellinger integral is finite, it is the
exponential moment of the log-likelihood ratio under `Q` restricted to `{dP/dQ ≠ 0}`. -/
private lemma hellingerIntegral_eq_lintegral_ofReal_exp_mul_llr
    (h : α ∈ interior {β : ℝ | hellingerIntegral β P Q ≠ ∞}) :
    hellingerIntegral α P Q =
      ∫⁻ x in {x | P.rnDeriv Q x ≠ 0}, ENNReal.ofReal (Real.exp (α * llr P Q x)) ∂Q := by
  have hnhds : ∀ᶠ β in 𝓝 α, hellingerIntegral β P Q ≠ ∞ := mem_interior_iff_mem_nhds.mp h
  -- Finiteness at some order above `α` forces `P ≪ Q` when `1 ≤ α`.
  have hα : α < 1 ∨ P ≪ Q := by
    by_contra! hn
    obtain ⟨β, hβ, hαβ⟩ :=
      ((hnhds.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi α))).exists
    exact hβ (hellingerIntegral_eq_top_of_not_absolutelyContinuous (hn.1.trans_lt hαβ) hn.2)
  -- Finiteness at some order below `α` forces `dP/dQ ≠ 0` almost everywhere when `α ≤ 0`.
  have hzero : ∀ᵐ x ∂Q, P.rnDeriv Q x = 0 → P.rnDeriv Q x ^ α = 0 := by
    rcases lt_or_ge 0 α with hα₀ | hα₀
    · exact ae_of_all _ fun x hx ↦ by rw [hx, ENNReal.zero_rpow_of_pos hα₀]
    obtain ⟨β, hβ, hβα⟩ :=
      ((hnhds.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio α))).exists
    have hβ₀ : β < 0 := lt_of_lt_of_le hβα hα₀
    rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inl (hβ₀.trans zero_lt_one))] at hβ
    filter_upwards [ae_lt_top ((P.measurable_rnDeriv Q).pow_const β) hβ] with x hx hx₀
    simp [hx₀, ENNReal.zero_rpow_of_neg hβ₀] at hx
  have hmeas : MeasurableSet {x | P.rnDeriv Q x ≠ 0} :=
    (P.measurable_rnDeriv Q (measurableSet_singleton 0)).compl
  rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow hα, ← lintegral_indicator hmeas]
  refine lintegral_congr_ae ?_
  filter_upwards [hzero, P.rnDeriv_lt_top Q] with x hx hfin
  by_cases hx₀ : P.rnDeriv Q x = 0
  · rw [hx hx₀, indicator_of_notMem (by simpa using hx₀)]
  · have hpos : 0 < (P.rnDeriv Q x).toReal := ENNReal.toReal_pos hx₀ hfin.ne
    rw [indicator_of_mem (by exact hx₀), llr, mul_comm, ← Real.rpow_def_of_pos hpos,
      ← ENNReal.ofReal_rpow_of_pos hpos, ENNReal.ofReal_toReal hfin.ne]

/-- In the interior of the set of real orders at which it is finite, the Hellinger integral is the
moment generating function of the log-likelihood ratio, for the restriction of `Q` to the set where
`dP/dQ` does not vanish. -/
theorem toReal_hellingerIntegral_eq_mgf
    (h : α ∈ interior {β : ℝ | hellingerIntegral β P Q ≠ ∞}) :
    (hellingerIntegral α P Q).toReal =
      mgf (llr P Q) (Q.restrict {x | P.rnDeriv Q x ≠ 0}) α := by
  rw [hellingerIntegral_eq_lintegral_ofReal_exp_mul_llr h, mgf,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (((measurable_llr P Q).const_mul α).exp.aestronglyMeasurable)]

/-- The orders in the interior of the finiteness set of the Hellinger integral are in the interior
of the interval on which the moment generating function of the log-likelihood ratio is defined. -/
private lemma interior_hellingerIntegral_ne_top_subset :
    interior {β : ℝ | hellingerIntegral β P Q ≠ ∞} ⊆
      interior (integrableExpSet (llr P Q) (Q.restrict {x | P.rnDeriv Q x ≠ 0})) := by
  refine interior_maximal (fun β hβ ↦ ?_) isOpen_interior
  have hfin : hellingerIntegral β P Q ≠ ∞ := interior_subset hβ
  rw [hellingerIntegral_eq_lintegral_ofReal_exp_mul_llr hβ] at hfin
  exact (lintegral_ofReal_ne_top_iff_integrable
    ((measurable_llr P Q).const_mul β).exp.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).mp hfin

private lemma toReal_hellingerIntegral_eventuallyEq_mgf
    (h : α ∈ interior {β : ℝ | hellingerIntegral β P Q ≠ ∞}) :
    (fun β ↦ (hellingerIntegral β P Q).toReal) =ᶠ[𝓝 α]
      mgf (llr P Q) (Q.restrict {x | P.rnDeriv Q x ≠ 0}) :=
  eventually_of_mem (isOpen_interior.mem_nhds h) fun _ ↦ toReal_hellingerIntegral_eq_mgf

/-- The Hellinger integral is an analytic function of the order in the interior of the set of real
orders at which it is finite. -/
theorem analyticAt_toReal_hellingerIntegral
    (h : α ∈ interior {β : ℝ | hellingerIntegral β P Q ≠ ∞}) :
    AnalyticAt ℝ (fun β ↦ (hellingerIntegral β P Q).toReal) α :=
  (analyticAt_mgf (interior_hellingerIntegral_ne_top_subset h)).congr
    (toReal_hellingerIntegral_eventuallyEq_mgf h).symm

/-- In the interior of the set of real orders at which it is finite, the Hellinger integral has
derivative `∫ (dP/dQ) ^ α log (dP/dQ) dQ` with respect to the order `α`. -/
theorem hasDerivAt_toReal_hellingerIntegral
    (h : α ∈ interior {β : ℝ | hellingerIntegral β P Q ≠ ∞}) :
    HasDerivAt (fun β ↦ (hellingerIntegral β P Q).toReal)
      (∫ x, (P.rnDeriv Q x).toReal ^ α * llr P Q x ∂Q) α := by
  have hderiv := (hasDerivAt_mgf (interior_hellingerIntegral_ne_top_subset h)).congr_of_eventuallyEq
    (toReal_hellingerIntegral_eventuallyEq_mgf h)
  have hmeas : MeasurableSet {x | P.rnDeriv Q x ≠ 0} :=
    (P.measurable_rnDeriv Q (measurableSet_singleton 0)).compl
  convert! hderiv using 1
  rw [← integral_indicator hmeas]
  refine integral_congr_ae ?_
  filter_upwards [P.rnDeriv_lt_top Q] with x hfin
  by_cases hx₀ : P.rnDeriv Q x = 0
  · simp [hx₀, llr]
  · rw [indicator_of_mem (by exact hx₀), Real.rpow_def_of_pos (ENNReal.toReal_pos hx₀ hfin.ne),
      llr, mul_comm, mul_comm α]

end SigmaFinite

/-- For finite measures, the orders in `(0, 1)` are in the interior of the set of orders at which
the Hellinger integral is finite. -/
theorem Ioo_subset_interior_hellingerIntegral_ne_top [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    Ioo (0 : ℝ) 1 ⊆ interior {β : ℝ | hellingerIntegral β P Q ≠ ∞} :=
  interior_maximal (fun _ hβ ↦ (hellingerIntegral_lt_top hβ.1.le hβ.2.le).ne) isOpen_Ioo

end TauCeti
