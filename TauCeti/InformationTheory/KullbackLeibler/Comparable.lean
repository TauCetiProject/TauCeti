/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.MeasureTheory.Measure.Smul
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral

/-!
# Relative entropy of comparable measures

Two measures `μ` and `ν` are *comparable* when `exp a • ν ≤ μ ≤ exp b • ν` for real numbers `a` and
`b`; for σ-finite measures their log-likelihood ratio then takes values in `[a, b]`. If the two
bounds are `exp (-t)` and `exp t`, their total variation distance and their relative entropies with
respect to each other are small with `t`:

```text
tvDist μ ν ≤ tanh (t / 2) * (μ univ + ν univ),
klDiv μ ν + klDiv ν μ ≤ t * tvDist μ ν.
```

The first estimate is `MeasureTheory.tvDist_le_tanh_mul_of_smul_le_of_le_smul`. The second one,
proved here for finite measures, is a reverse Pinsker inequality. For probability measures
the two give `tvDist μ ν ≤ t` and `klDiv μ ν ≤ t ^ 2`.

## Main statements

* `TauCeti.ae_llr_mem_Icc_of_smul_le_of_le_smul`: the log-likelihood ratio of comparable measures is
  bounded.
* `TauCeti.exists_eq_withDensity_exp_of_smul_le_of_le_smul`: comparable measures have a bounded
  log-density. The converse is `MeasureTheory.smul_le_and_le_smul_withDensity_exp`.
* `TauCeti.klDiv_add_klDiv_le_ofReal_mul_tvDist`: the relative entropy bound.

## References

* I. Sason and S. Verdú, *f-divergence inequalities*, IEEE Trans. Inform. Theory 62 (2016),
  5973–6006, for reverse Pinsker inequalities under bounds on the log-likelihood ratio.
-/

public section

open MeasureTheory InformationTheory Set
open scoped ENNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {a b t : ℝ}

private theorem absolutelyContinuous_of_ofReal_exp_smul_le
    (h : ENNReal.ofReal (Real.exp a) • ν ≤ μ) : ν ≪ μ :=
  (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.2 (Real.exp_pos a)).ne').trans
    (Measure.absolutelyContinuous_of_le h)

/-- If `exp a • ν ≤ μ ≤ exp b • ν` for a σ-finite measure `ν`, then the log-likelihood ratio of `μ`
and `ν` takes values in `[a, b]` almost everywhere. -/
theorem ae_llr_mem_Icc_of_smul_le_of_le_smul [SigmaFinite ν]
    (ha : ENNReal.ofReal (Real.exp a) • ν ≤ μ) (hb : μ ≤ ENNReal.ofReal (Real.exp b) • ν) :
    ∀ᵐ x ∂ν, llr μ ν x ∈ Icc a b := by
  have hνμ : ν ≪ μ := absolutelyContinuous_of_ofReal_exp_smul_le ha
  rw [Measure.smul_le_iff_le_inv_smul (ENNReal.ofReal_pos.2 (Real.exp_pos a)).ne'
    ENNReal.ofReal_ne_top, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos a), ← Real.exp_neg,
    Measure.ofReal_smul] at ha
  rw [Measure.ofReal_smul] at hb
  have : SigmaFinite μ := Measure.sigmaFinite_of_le _ hb
  filter_upwards [hνμ.ae_le (ae_llr_le_log_of_le_smul hb), ae_llr_le_log_of_le_smul ha,
    neg_llr hνμ] with x h₁ h₂ h₃
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_exp] at h₁ h₂
  rw [Pi.neg_apply] at h₃
  exact ⟨by linarith, h₁⟩

/-- If `exp a • ν ≤ μ ≤ exp b • ν` for a σ-finite measure `ν` and `a ≤ b`, then `μ` has density
`exp g` against `ν`, for a measurable function `g` with values in `[a, b]`. -/
theorem exists_eq_withDensity_exp_of_smul_le_of_le_smul [SigmaFinite ν] (hab : a ≤ b)
    (ha : ENNReal.ofReal (Real.exp a) • ν ≤ μ) (hb : μ ≤ ENNReal.ofReal (Real.exp b) • ν) :
    ∃ g : α → ℝ, Measurable g ∧ (∀ x, g x ∈ Icc a b) ∧
      μ = ν.withDensity fun x ↦ ENNReal.ofReal (Real.exp (g x)) := by
  have hνμ : ν ≪ μ := absolutelyContinuous_of_ofReal_exp_smul_le ha
  have hμν : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hb
  have : SigmaFinite μ := Measure.sigmaFinite_of_le _ (Measure.ofReal_smul _ ν ▸ hb)
  refine ⟨fun x ↦ projIcc a b hab (llr μ ν x),
    (continuous_subtypeVal.comp continuous_projIcc).measurable.comp (measurable_llr μ ν),
    fun x ↦ (projIcc a b hab _).property, ?_⟩
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ν hμν]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_llr_mem_Icc_of_smul_le_of_le_smul ha hb, exp_llr_of_ac' μ ν hνμ,
    Measure.rnDeriv_ne_top μ ν] with x h₁ h₂ h₃
  rw [projIcc_of_mem hab h₁, h₂, ENNReal.ofReal_toReal h₃]

/-- **A reverse Pinsker inequality.** If `exp (-t) • ν ≤ μ ≤ exp t • ν` for a finite measure `ν`,
then the relative entropies of `μ` and `ν` with respect to each other have sum at most
`t * tvDist μ ν`. -/
theorem klDiv_add_klDiv_le_ofReal_mul_tvDist [IsFiniteMeasure ν]
    (h₁ : ENNReal.ofReal (Real.exp (-t)) • ν ≤ μ) (h₂ : μ ≤ ENNReal.ofReal (Real.exp t) • ν) :
    klDiv μ ν + klDiv ν μ ≤ ENNReal.ofReal (t * tvDist μ ν) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le _ (Measure.ofReal_smul _ ν ▸ h₂)
  have hνμ : ν ≪ μ := absolutelyContinuous_of_ofReal_exp_smul_le h₁
  have hμν : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul h₂
  have hν : ∀ᵐ x ∂ν, ‖llr μ ν x‖ ≤ t :=
    (ae_llr_mem_Icc_of_smul_le_of_le_smul h₁ h₂).mono fun x hx ↦ abs_le.2 hx
  have hμ := hμν.ae_le hν
  have hm (m : Measure α) : AEStronglyMeasurable (llr μ ν) m :=
    (stronglyMeasurable_llr μ ν).aestronglyMeasurable
  have hiμ : Integrable (llr μ ν) μ := .of_bound (hm μ) t hμ
  have hneg : llr ν μ =ᵐ[ν] -llr μ ν := (neg_llr hνμ).mono fun x hx ↦ neg_eq_iff_eq_neg.1 hx
  have hiν : Integrable (llr ν μ) ν :=
    (integrable_congr hneg).2 (Integrable.of_bound (hm ν) t hν).neg
  have hllr : ∫ x, llr ν μ x ∂ν = -∫ x, llr μ ν x ∂ν :=
    (integral_congr_ae hneg).trans (integral_neg _)
  rw [klDiv_of_ac_of_integrable hμν hiμ, klDiv_of_ac_of_integrable hνμ hiν, ← ENNReal.ofReal_add
    (integral_llr_add_sub_measure_univ_nonneg hμν hiμ)
    (integral_llr_add_sub_measure_univ_nonneg hνμ hiν)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := (le_abs_self _).trans (norm_integral_sub_integral_le_mul_tvDist (hm μ) (hm ν) hμ hν)
  linarith

end TauCeti
