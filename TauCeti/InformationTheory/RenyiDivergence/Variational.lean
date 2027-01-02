/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.InformationTheory.RenyiDivergence.RenyiMeasure
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Bool
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv

/-!
# The variational formula for the Rényi divergence

For probability measures `μ` and `ν` and an order `0 < a < 1`, the Rényi divergence is a minimum of
weighted sums of relative entropies:
`(1 - a) D_a(μ ‖ ν) = min_ξ (a KL(ξ ‖ μ) + (1 - a) KL(ξ ‖ ν))` over all probability measures `ξ`.
This expresses the Rényi divergences of orders below `1` through the Kullback–Leibler divergence.

The formula follows from a *compensation identity*: for every probability measure `ξ` that is
absolutely continuous with respect to both `μ` and `ν`,
`a KL(ξ ‖ μ) + (1 - a) KL(ξ ‖ ν) = KL(ξ ‖ ρ) + (1 - a) D_a(μ ‖ ν)`, where `ρ` is the Rényi measure
`TauCeti.renyiMeasure a μ ν`, the normalized geometric mean of `μ` and `ν`. Both sides may be
infinite. So if `μ` and `ν` are not mutually singular, `ρ` is the only law at which the minimum is
attained. If they are mutually singular, every term is `∞`.

## Main results

* `TauCeti.mul_llr_add_mul_llr_ae_eq`: the compensation identity for log-likelihood ratios, which
  holds `ξ`-almost everywhere for σ-finite `μ`, `ν` and `ξ` with `ξ ≪ μ` and `ξ ≪ ν`, and
  `0 ≤ a ≤ 1`.
* `TauCeti.mul_klDiv_add_mul_klDiv`: the compensation identity. In this result and the next three
  items, `μ` and `ν` are probability measures and `0 < a < 1`.
* `TauCeti.mul_renyiDiv_eq_iInf_klDiv`: the variational formula.
* `TauCeti.mul_klDiv_renyiMeasure_add_mul_klDiv_renyiMeasure`: if `D_a(μ ‖ ν) ≠ ∞`, the infimum is
  attained at the Rényi measure. Under the same hypothesis,
  `TauCeti.klDiv_renyiMeasure_left_ne_top` and `TauCeti.klDiv_renyiMeasure_right_ne_top` say that
  both relative entropies are finite there.
* `TauCeti.mul_klDiv_add_mul_klDiv_eq_mul_renyiDiv_iff`: if `D_a(μ ‖ ν) ≠ ∞`, it is attained
  nowhere else.
* `TauCeti.measure_true_mul_renyiDiv_eq_iInf_klDiv`: the variational formula for the joint law of a
  random hypothesis with prior `π` on `Bool`, `π{false} ≠ 0`, and an observation.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459: Theorem 30.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`Statlib/Divergence/Renyi/Variational.lean` by Rémy Degenne and Lorenzo Luccioli, section
`Variational`. The proof of the compensation identity is different: it uses the integrability of
log-likelihood ratios instead of an integral of extended-real functions.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ ν ξ : Measure X} {a : ℝ}

/-- **Compensation identity for log-likelihood ratios.** Let `0 ≤ a ≤ 1` and let `μ`, `ν` and `ξ` be
σ-finite measures with `ξ` absolutely continuous with respect to both `μ` and `ν`. Then, `ξ`-almost
everywhere, the sum of the log-likelihood ratios of `ξ` with respect to `μ` and `ν`, with weights
`a` and `1 - a`, is the log-likelihood ratio of `ξ` with respect to the Rényi measure plus the
constant `renyiMeasureExponent a μ ν`. For probability measures `μ` and `ν` and `a ≠ 0`, the
constant is `(1 - a) D_a(μ ‖ ν)`, with an infinite divergence replaced by `0`. -/
theorem mul_llr_add_mul_llr_ae_eq [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ξ] (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ 1) (hξμ : ξ ≪ μ) (hξν : ξ ≪ ν) :
    (fun x ↦ a * llr ξ μ x + (1 - a) * llr ξ ν x) =ᵐ[ξ]
      fun x ↦ llr ξ (renyiMeasure a μ ν) x + renyiMeasureExponent a μ ν := by
  have := sigmaFinite_renyiMeasure (μ := μ) (ν := ν) ha₀ ha₁
  have hμ := Measure.absolutelyContinuous_self_add μ ν
  have hν := Measure.absolutelyContinuous_add_self μ ν
  have hξ : ξ ≪ μ + ν := hξμ.trans hμ
  -- The density of the Rényi measure relative to `μ + ν` gives its log-likelihood ratio.
  have hρ : ∀ᵐ x ∂ξ, llr (renyiMeasure a μ ν) (μ + ν) x =
      a * llr μ (μ + ν) x + (1 - a) * llr ν (μ + ν) x +
        renyiMeasureExponent a μ ν := by
    have hd := Measure.rnDeriv_withDensity (μ + ν) (f := fun x ↦
      μ.rnDeriv (μ + ν) x ^ a * ν.rnDeriv (μ + ν) x ^ (1 - a) *
        ENNReal.ofReal (Real.exp (renyiMeasureExponent a μ ν))) (by fun_prop)
    rw [← renyiMeasure_def] at hd
    filter_upwards [hξ.ae_le hd, hξμ.ae_le (Measure.toReal_rnDeriv_pos hμ),
      hξν.ae_le (Measure.toReal_rnDeriv_pos hν)] with x hx hp₀ hq₀
    simp only [llr_def, hx, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hp₀, Real.log_rpow hq₀, Real.log_exp]
  filter_upwards [hρ, llr_add_llr hξμ hξ, llr_add_llr hξν hξ,
    llr_add_llr (absolutelyContinuous_renyiMeasure a hξμ hξν) hξ] with x hx h₁ h₂ h₃
  simp only [Pi.add_apply] at h₁ h₂ h₃
  linear_combination a * h₁ + (1 - a) * h₂ - h₃ + hx

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **Compensation identity.** Let `0 < a < 1` and let `ξ` be a probability measure that is
absolutely continuous with respect to the probability measures `μ` and `ν`. Then
`a KL(ξ ‖ μ) + (1 - a) KL(ξ ‖ ν)` exceeds `(1 - a) D_a(μ ‖ ν)` by the relative entropy of `ξ` with
respect to the Rényi measure. Both sides may be `∞`. -/
theorem mul_klDiv_add_mul_klDiv [IsProbabilityMeasure ξ] (ha₀ : 0 < a) (ha₁ : a < 1)
    (hξμ : ξ ≪ μ) (hξν : ξ ≪ ν) :
    ENNReal.ofReal a * klDiv ξ μ + ENNReal.ofReal (1 - a) * klDiv ξ ν =
      klDiv ξ (renyiMeasure a μ ν) + ENNReal.ofReal (1 - a) * renyiDiv a μ ν := by
  have hb₀ : 0 < 1 - a := sub_pos.mpr ha₁
  -- The probability measure `ξ` is dominated by both `μ` and `ν`, so they are not singular.
  have hR : renyiDiv a μ ν ≠ ∞ := fun h ↦ IsProbabilityMeasure.ne_zero ξ <|
    Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hξν
      (((renyiDiv_eq_top_iff_mutuallySingular ha₀.le ha₁).mp h).mono_ac hξμ .rfl)
  have := isProbabilityMeasure_renyiMeasure ha₀ hR
  have hξρ := absolutelyContinuous_renyiMeasure a hξμ hξν
  have hllr := mul_llr_add_mul_llr_ae_eq ha₀.le ha₁.le hξμ hξν
  rw [renyiMeasureExponent_eq_mul_toReal_renyiDiv ha₀.ne'] at hllr
  -- The left side is finite exactly when the right side is.
  have hiff : Integrable (llr ξ (renyiMeasure a μ ν)) ξ ↔
      Integrable (llr ξ μ) ξ ∧ Integrable (llr ξ ν) ξ := by
    rw [← integrable_mul_llr_add_mul_llr_iff ha₀ hb₀ hξμ hξν, integrable_congr hllr,
      integrable_add_iff_integrable_left' (integrable_const _)]
  by_cases h : Integrable (llr ξ μ) ξ ∧ Integrable (llr ξ ν) ξ
  swap
  · rw [klDiv_of_not_integrable (mt hiff.mp h), top_add, ENNReal.add_eq_top]
    refine (not_and_or.mp h).imp (fun h ↦ ?_) (fun h ↦ ?_) <;>
      rw [klDiv_of_not_integrable h, ENNReal.mul_top (by simpa)]
  have hint := integral_congr_ae hllr
  rw [integral_add (h.1.const_mul a) (h.2.const_mul (1 - a)), integral_const_mul,
    integral_const_mul, integral_add (hiff.mpr h) (integrable_const _), integral_const,
    probReal_univ, one_smul] at hint
  have h₁ := integral_llr_add_sub_measure_univ_nonneg hξμ h.1
  have h₂ := integral_llr_add_sub_measure_univ_nonneg hξν h.2
  have h₃ := integral_llr_add_sub_measure_univ_nonneg hξρ (hiff.mpr h)
  rw [klDiv_of_ac_of_integrable hξμ h.1, klDiv_of_ac_of_integrable hξν h.2,
    klDiv_of_ac_of_integrable hξρ (hiff.mpr h), ← ENNReal.ofReal_toReal hR]
  simp only [probReal_univ, add_sub_cancel_right] at h₁ h₂ h₃ ⊢
  rw [← ENNReal.ofReal_mul ha₀.le, ← ENNReal.ofReal_mul hb₀.le, ← ENNReal.ofReal_mul hb₀.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add h₃ (by positivity), hint]

/-- For `0 < a < 1` and probability measures `μ` and `ν` with `D_a(μ ‖ ν) ≠ ∞`, the infimum in the
variational formula `mul_renyiDiv_eq_iInf_klDiv` is attained at the Rényi measure. -/
theorem mul_klDiv_renyiMeasure_add_mul_klDiv_renyiMeasure (ha₀ : 0 < a) (ha₁ : a < 1)
    (h : renyiDiv a μ ν ≠ ∞) :
    ENNReal.ofReal a * klDiv (renyiMeasure a μ ν) μ +
        ENNReal.ofReal (1 - a) * klDiv (renyiMeasure a μ ν) ν =
      ENNReal.ofReal (1 - a) * renyiDiv a μ ν := by
  have := isProbabilityMeasure_renyiMeasure ha₀ h
  rw [mul_klDiv_add_mul_klDiv ha₀ ha₁ (renyiMeasure_absolutelyContinuous_left ha₀)
    (renyiMeasure_absolutelyContinuous_right ha₁), klDiv_self, zero_add]

/-- For `0 < a < 1`, the Rényi measure of probability measures with `D_a(μ ‖ ν) ≠ ∞` has finite
relative entropy with respect to `μ`. -/
theorem klDiv_renyiMeasure_left_ne_top (ha₀ : 0 < a) (ha₁ : a < 1) (h : renyiDiv a μ ν ≠ ∞) :
    klDiv (renyiMeasure a μ ν) μ ≠ ∞ := by
  have hfin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1 - a)) h
  rw [← mul_klDiv_renyiMeasure_add_mul_klDiv_renyiMeasure ha₀ ha₁ h] at hfin
  intro htop
  simp [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr ha₀)] at hfin

/-- For `0 < a < 1`, the Rényi measure of probability measures with `D_a(μ ‖ ν) ≠ ∞` has finite
relative entropy with respect to `ν`. -/
theorem klDiv_renyiMeasure_right_ne_top (ha₀ : 0 < a) (ha₁ : a < 1) (h : renyiDiv a μ ν ≠ ∞) :
    klDiv (renyiMeasure a μ ν) ν ≠ ∞ := by
  have hfin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1 - a)) h
  rw [← mul_klDiv_renyiMeasure_add_mul_klDiv_renyiMeasure ha₀ ha₁ h] at hfin
  intro htop
  simp [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr ha₁))] at hfin

/-- For `0 < a < 1` and probability measures `μ`, `ν` and `ξ`, the sum of the relative entropies of
`ξ` with respect to `μ` and `ν`, with weights `a` and `1 - a`, is at least `(1 - a) D_a(μ ‖ ν)`. -/
theorem mul_renyiDiv_le_mul_klDiv_add_mul_klDiv [IsProbabilityMeasure ξ] (ha₀ : 0 < a)
    (ha₁ : a < 1) :
    ENNReal.ofReal (1 - a) * renyiDiv a μ ν ≤
      ENNReal.ofReal a * klDiv ξ μ + ENNReal.ofReal (1 - a) * klDiv ξ ν := by
  by_cases h : ENNReal.ofReal a * klDiv ξ μ + ENNReal.ofReal (1 - a) * klDiv ξ ν = ∞
  · exact h ▸ le_top
  obtain ⟨hξμ, hξν⟩ := absolutelyContinuous_of_mul_klDiv_add_mul_klDiv_ne_top
    (ENNReal.ofReal_ne_zero_iff.mpr ha₀) (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr ha₁)) h
  rw [mul_klDiv_add_mul_klDiv ha₀ ha₁ hξμ hξν]
  exact le_add_self

/-- **Variational formula for the Rényi divergence** (van Erven and Harremoës, Theorem 30). For
probability measures `μ` and `ν` and `0 < a < 1`, `(1 - a) D_a(μ ‖ ν)` is the infimum of
`a KL(ξ ‖ μ) + (1 - a) KL(ξ ‖ ν)` over all probability measures `ξ`. -/
theorem mul_renyiDiv_eq_iInf_klDiv (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (ha₀ : 0 < a) (ha₁ : a < 1) :
    ENNReal.ofReal (1 - a) * renyiDiv a μ ν =
      ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ),
        ENNReal.ofReal a * klDiv ξ μ + ENNReal.ofReal (1 - a) * klDiv ξ ν := by
  refine le_antisymm (le_iInf₂ fun ξ _ ↦ mul_renyiDiv_le_mul_klDiv_add_mul_klDiv ha₀ ha₁) ?_
  by_cases h : renyiDiv a μ ν = ∞
  · rw [h, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr ha₁))]
    exact le_top
  · exact iInf₂_le_of_le (renyiMeasure a μ ν) (isProbabilityMeasure_renyiMeasure ha₀ h)
      (mul_klDiv_renyiMeasure_add_mul_klDiv_renyiMeasure ha₀ ha₁ h).le

/-- For `0 < a < 1` and probability measures with `D_a(μ ‖ ν) ≠ ∞`, the Rényi measure is the only
probability measure at which the infimum in `mul_renyiDiv_eq_iInf_klDiv` is attained. -/
theorem mul_klDiv_add_mul_klDiv_eq_mul_renyiDiv_iff [IsProbabilityMeasure ξ] (ha₀ : 0 < a)
    (ha₁ : a < 1) (h : renyiDiv a μ ν ≠ ∞) :
    ENNReal.ofReal a * klDiv ξ μ + ENNReal.ofReal (1 - a) * klDiv ξ ν =
      ENNReal.ofReal (1 - a) * renyiDiv a μ ν ↔ ξ = renyiMeasure a μ ν := by
  have hρ := isProbabilityMeasure_renyiMeasure ha₀ h
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hfin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1 - a)) h
    obtain ⟨hξμ, hξν⟩ := absolutelyContinuous_of_mul_klDiv_add_mul_klDiv_ne_top
      (ENNReal.ofReal_ne_zero_iff.mpr ha₀) (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr ha₁))
      (heq ▸ hfin)
    rw [mul_klDiv_add_mul_klDiv ha₀ ha₁ hξμ hξν] at heq
    exact klDiv_eq_zero_iff.mp
      ((ENNReal.add_left_inj hfin).mp (heq.trans (zero_add _).symm))
  · subst heq
    exact mul_klDiv_renyiMeasure_add_mul_klDiv_renyiMeasure ha₀ ha₁ h

/-- **Variational formula in terms of a prior.** Let `π` be a probability measure on `Bool`, the
prior law of a hypothesis, and let the observation have law `μ` under `false` and `ν` under `true`.
If `π{false} ≠ 0`, then `π{true} D_a(μ ‖ ν)`, for the order `a = π{false}`, is the infimum over all
probability measures `ξ` of the relative entropy of `π × ξ`, under which the hypothesis and the
observation are independent, with respect to their joint law. For `π{false} = 0` the order would be
`0`, and the formula fails: the infimum is `0`, attained at `ν`, while `D_0(μ ‖ ν)` need not
vanish. -/
theorem measure_true_mul_renyiDiv_eq_iInf_klDiv (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (π : Measure Bool) [IsProbabilityMeasure π] (h₀ : π {false} ≠ 0) :
    π {true} * renyiDiv (π.real {false}) μ ν =
      ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ),
        klDiv (π.prod ξ) (π ⊗ₘ Kernel.boolKernel μ ν) := by
  have key (ξ : Measure X) [IsProbabilityMeasure ξ] :
      klDiv (π.prod ξ) (π ⊗ₘ Kernel.boolKernel μ ν) =
        π {false} * klDiv ξ μ + π {true} * klDiv ξ ν := by
    rw [← Measure.compProd_const, klDiv_compProd_right, lintegral_fintype]
    simp [mul_comm, add_comm]
  rcases eq_or_ne (π {true}) 0 with h₁ | h₁
  · rw [h₁, zero_mul, eq_comm, ← nonpos_iff_eq_zero]
    exact iInf₂_le_of_le μ inferInstance (by simp [key, h₁])
  have ha₀ : 0 < π.real {false} := ENNReal.toReal_pos h₀ (measure_ne_top _ _)
  have hb₀ : 0 < 1 - π.real {false} :=
    probReal_singleton_true_eq_one_sub (μ := π) ▸ ENNReal.toReal_pos h₁ (measure_ne_top _ _)
  have h := mul_renyiDiv_eq_iInf_klDiv μ ν ha₀ (sub_pos.mp hb₀)
  rw [← probReal_singleton_true_eq_one_sub, ofReal_measureReal, ofReal_measureReal] at h
  rw [h]
  exact iInf_congr fun ξ ↦ iInf_congr fun _ ↦ (key ξ).symm

end TauCeti
