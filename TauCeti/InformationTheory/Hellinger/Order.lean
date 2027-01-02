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
public import Mathlib.Probability.Moments.IntegrableExpMul
public import TauCeti.InformationTheory.Hellinger.Integral
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Probability.Moments.Basic

/-!
# Regularity of the Hellinger integral in the order

For σ-finite measures `P` and `Q`, the Hellinger integral `H α = ∫⁻ p ^ α q ^ (1 - α)` is studied
as a function of the order `α`. In the interior of the set of real orders at which it is finite it
is analytic, with derivative `∫ (dP/dQ) ^ α log (dP/dQ) dQ`. Continuity on the whole set, end points
included, except at the order `1` if `P` is not absolutely continuous with respect to `Q` and at the
order `0` if `Q` is not absolutely continuous with respect to `P`, is
`TauCeti.continuousOn_hellingerIntegral`, proved in
`TauCeti.InformationTheory.Hellinger.Continuity`.

These statements come from the formula
`H α = ∫ exp (α log (dP/dQ)) dQ`, with the integral over `{dP/dQ ≠ 0}`: the Hellinger integral is
the moment generating function of the log-likelihood ratio under the restriction of `Q` to this set.

## Main results

* `TauCeti.hellingerIntegral_eq_lintegral_exp_llr`: for `α > 0` and `P ≪ Q`, the Hellinger integral
  as an exponential moment of the log-likelihood ratio under `P`.
* `TauCeti.toReal_hellingerIntegral_eq_mgf`: the Hellinger integral as a moment generating function.
* `TauCeti.interior_hellingerIntegral_ne_top_subset_interior_integrableExpSet`: in the interior of
  the set of orders at which the Hellinger integral is finite, the log-likelihood ratio has
  exponential moments.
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

/-- The orders at which the Hellinger integral is the exponential moment of the log-likelihood ratio
include the interior of the set of orders at which it is finite. -/
private lemma lt_one_or_absolutelyContinuous_and_pos_or_absolutelyContinuous
    (h : α ∈ interior {β : ℝ | hellingerIntegral β P Q ≠ ∞}) :
    (α < 1 ∨ P ≪ Q) ∧ (0 < α ∨ Q ≪ P) := by
  have hnhds : ∀ᶠ β in 𝓝 α, hellingerIntegral β P Q ≠ ∞ := mem_interior_iff_mem_nhds.mp h
  constructor
  · -- Finiteness at some order above `α` forces `P ≪ Q` when `1 ≤ α`.
    by_contra! hn
    obtain ⟨β, hαβ, hβ⟩ := hnhds.exists_gt
    exact hβ (hellingerIntegral_eq_top_of_not_absolutelyContinuous (hn.1.trans_lt hαβ) hn.2)
  · -- Finiteness at some order below `α` forces `Q ≪ P` when `α ≤ 0`.
    by_contra! hn
    obtain ⟨β, hβα, hβ⟩ := hnhds.exists_lt
    rw [← hellingerIntegral_one_sub] at hβ
    exact hβ (hellingerIntegral_eq_top_of_not_absolutelyContinuous (by linarith [hn.1]) hn.2)

/-- For positive orders and `P ≪ Q`, the Hellinger integral is the exponential moment of
the log-likelihood ratio under `P`, including when this moment is infinite. -/
theorem hellingerIntegral_eq_lintegral_exp_llr (hα : 0 < α)
    (hPQ : P ≪ Q) :
    hellingerIntegral α P Q =
      ∫⁻ x, ENNReal.ofReal (Real.exp ((α - 1) * llr P Q x)) ∂P := by
  rw [← hellingerIntegral_one_sub α Q P,
    hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inl (sub_lt_self _ hα))]
  refine lintegral_congr_ae ?_
  filter_upwards [exp_neg_llr hPQ, Q.rnDeriv_lt_top P] with x hx hfin
  have heq : (α - 1) * llr P Q x = -llr P Q x * (1 - α) := by ring
  rw [heq, Real.exp_mul, ← ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), hx,
    ENNReal.ofReal_toReal hfin.ne]

/-- The Hellinger integral is the exponential moment of the log-likelihood ratio under `Q`
restricted to `{dP/dQ ≠ 0}`. -/
private lemma hellingerIntegral_eq_lintegral_ofReal_exp_mul_llr (h₁ : α < 1 ∨ P ≪ Q)
    (h₀ : 0 < α ∨ Q ≪ P) :
    hellingerIntegral α P Q =
      ∫⁻ x in {x | P.rnDeriv Q x ≠ 0}, ENNReal.ofReal (Real.exp (α * llr P Q x)) ∂Q := by
  have hzero : ∀ᵐ x ∂Q, P.rnDeriv Q x = 0 → P.rnDeriv Q x ^ α = 0 := by
    rcases h₀ with hα₀ | hQP
    · exact ae_of_all _ fun x hx ↦ by rw [hx, ENNReal.zero_rpow_of_pos hα₀]
    · filter_upwards [Measure.rnDeriv_pos' hQP] with x hx hx₀ using absurd hx₀ hx.ne'
  have hmeas : MeasurableSet {x | P.rnDeriv Q x ≠ 0} :=
    measurableSet_support (P.measurable_rnDeriv Q)
  rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow h₁, ← lintegral_indicator hmeas]
  refine lintegral_congr_ae ?_
  filter_upwards [hzero, P.rnDeriv_lt_top Q] with x hx hfin
  by_cases hx₀ : P.rnDeriv Q x = 0
  · rw [hx hx₀, indicator_of_notMem (by simpa using hx₀)]
  · have hpos : 0 < (P.rnDeriv Q x).toReal := ENNReal.toReal_pos hx₀ hfin.ne
    rw [indicator_of_mem (by exact hx₀), llr, mul_comm, ← Real.rpow_def_of_pos hpos,
      ← ENNReal.ofReal_rpow_of_pos hpos, ENNReal.ofReal_toReal hfin.ne]

/-- The Hellinger integral is the moment generating function of the log-likelihood ratio, for the
restriction of `Q` to the set where `dP/dQ` does not vanish. This holds at the orders in `(0, 1)`,
at the orders `α ≥ 1` if `P ≪ Q`, and at the orders `α ≤ 0` if `Q ≪ P`. When the Hellinger integral
is infinite both sides are `0`. -/
theorem toReal_hellingerIntegral_eq_mgf (h₁ : α < 1 ∨ P ≪ Q) (h₀ : 0 < α ∨ Q ≪ P) :
    (hellingerIntegral α P Q).toReal =
      mgf (llr P Q) (Q.restrict {x | P.rnDeriv Q x ≠ 0}) α := by
  rw [hellingerIntegral_eq_lintegral_ofReal_exp_mul_llr h₁ h₀,
    mgf_eq_toReal_lintegral (measurable_llr P Q).aemeasurable]

/-- The orders in the interior of the finiteness set of the Hellinger integral are in the interior
of the interval on which the moment generating function of the log-likelihood ratio is defined. With
Mathlib's results on `integrableExpSet`, this gives the integrability of
`exp (α * llr P Q)` and of its products with powers of `llr P Q` at these orders. -/
theorem interior_hellingerIntegral_ne_top_subset_interior_integrableExpSet :
    interior {β : ℝ | hellingerIntegral β P Q ≠ ∞} ⊆
      interior (integrableExpSet (llr P Q) (Q.restrict {x | P.rnDeriv Q x ≠ 0})) := by
  refine interior_maximal (fun β hβ ↦ ?_) isOpen_interior
  have hfin : hellingerIntegral β P Q ≠ ∞ := interior_subset hβ
  obtain ⟨h₁, h₀⟩ := lt_one_or_absolutelyContinuous_and_pos_or_absolutelyContinuous hβ
  rw [hellingerIntegral_eq_lintegral_ofReal_exp_mul_llr h₁ h₀] at hfin
  exact (lintegral_ofReal_ne_top_iff_integrable
    ((measurable_llr P Q).const_mul β).exp.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).mp hfin

private lemma toReal_hellingerIntegral_eventuallyEq_mgf
    (h : α ∈ interior {β : ℝ | hellingerIntegral β P Q ≠ ∞}) :
    (fun β ↦ (hellingerIntegral β P Q).toReal) =ᶠ[𝓝 α]
      mgf (llr P Q) (Q.restrict {x | P.rnDeriv Q x ≠ 0}) :=
  eventually_of_mem (isOpen_interior.mem_nhds h) fun _ hβ ↦
    have ⟨h₁, h₀⟩ := lt_one_or_absolutelyContinuous_and_pos_or_absolutelyContinuous hβ
    toReal_hellingerIntegral_eq_mgf h₁ h₀

/-- The Hellinger integral is an analytic function of the order in the interior of the set of real
orders at which it is finite. -/
theorem analyticAt_toReal_hellingerIntegral
    (h : α ∈ interior {β : ℝ | hellingerIntegral β P Q ≠ ∞}) :
    AnalyticAt ℝ (fun β ↦ (hellingerIntegral β P Q).toReal) α :=
  (analyticAt_mgf (interior_hellingerIntegral_ne_top_subset_interior_integrableExpSet h)).congr
    (toReal_hellingerIntegral_eventuallyEq_mgf h).symm

/-- In the interior of the set of real orders at which it is finite, the Hellinger integral has
derivative `∫ (dP/dQ) ^ α log (dP/dQ) dQ` with respect to the order `α`. -/
theorem hasDerivAt_toReal_hellingerIntegral
    (h : α ∈ interior {β : ℝ | hellingerIntegral β P Q ≠ ∞}) :
    HasDerivAt (fun β ↦ (hellingerIntegral β P Q).toReal)
      (∫ x, (P.rnDeriv Q x).toReal ^ α * llr P Q x ∂Q) α := by
  have hderiv := (hasDerivAt_mgf
    (interior_hellingerIntegral_ne_top_subset_interior_integrableExpSet h)).congr_of_eventuallyEq
      (toReal_hellingerIntegral_eventuallyEq_mgf h)
  have hmeas : MeasurableSet {x | P.rnDeriv Q x ≠ 0} :=
    measurableSet_support (P.measurable_rnDeriv Q)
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
