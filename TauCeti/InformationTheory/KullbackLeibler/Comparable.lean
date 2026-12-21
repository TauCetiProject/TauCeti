/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral

/-!
# Total variation and relative entropy of comparable measures

Two measures `μ` and `ν` are *comparable* when `exp a • ν ≤ μ ≤ exp b • ν` for real numbers `a` and
`b`; for σ-finite measures their log-likelihood ratio then takes values in `[a, b]`. If the two
bounds are `exp (-t)` and `exp t`, their total variation distance and their relative entropies with
respect to each other are small with `t`:

```text
tvDist μ ν ≤ tanh (t / 2) * (μ univ + ν univ),
klDiv μ ν + klDiv ν μ ≤ t * tvDist μ ν.
```

The second estimate, for finite measures, is a reverse Pinsker inequality. For probability measures
the two give `tvDist μ ν ≤ t` and `klDiv μ ν ≤ t ^ 2`.

## Main statements

* `TauCeti.ae_llr_mem_Icc_of_smul_le_of_le_smul`: the log-likelihood ratio of comparable measures is
  bounded.
* `TauCeti.exists_eq_withDensity_exp_of_smul_le_of_le_smul` and
  `TauCeti.smul_le_and_le_smul_withDensity_exp`: comparable measures are those with a bounded
  log-density.
* `TauCeti.smul_le_and_le_smul_tilted`: tilting a finite measure by a bounded function gives a
  comparable measure.
* `TauCeti.tvDist_le_tanh_mul_of_smul_le_of_le_smul`: the total variation bound.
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

/-- A lower bound `exp a • ν ≤ μ` read as an upper bound on `ν`. -/
private theorem le_smul_of_smul_le (h : ENNReal.ofReal (Real.exp a) • ν ≤ μ) :
    ν ≤ (Real.exp (-a)).toNNReal • μ := by
  refine Measure.le_iff.2 fun s _ ↦ ?_
  have := mul_le_mul_right (h s) (ENNReal.ofReal (Real.exp (-a)))
  rwa [smul_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul] at this

/-- If `exp a • ν ≤ μ ≤ exp b • ν` for a σ-finite measure `ν`, then the log-likelihood ratio of `μ`
and `ν` takes values in `[a, b]` almost everywhere. -/
theorem ae_llr_mem_Icc_of_smul_le_of_le_smul [SigmaFinite ν]
    (ha : ENNReal.ofReal (Real.exp a) • ν ≤ μ) (hb : μ ≤ ENNReal.ofReal (Real.exp b) • ν) :
    ∀ᵐ x ∂ν, llr μ ν x ∈ Icc a b := by
  have ha' := le_smul_of_smul_le ha
  have hνμ : ν ≪ μ := Measure.absolutelyContinuous_of_le_smul ha'
  have : SigmaFinite μ := Measure.sigmaFinite_of_le ((Real.exp b).toNNReal • ν) hb
  filter_upwards [hνμ.ae_le (ae_llr_le_log_of_le_smul (c := (Real.exp b).toNNReal) hb),
    ae_llr_le_log_of_le_smul ha', neg_llr hνμ] with x h₁ h₂ h₃
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_exp] at h₁ h₂
  rw [Pi.neg_apply] at h₃
  exact ⟨by linarith, h₁⟩

/-- If `exp a • ν ≤ μ ≤ exp b • ν` for a σ-finite measure `ν` and `a ≤ b`, then `μ` has density
`exp g` against `ν`, for a measurable function `g` with values in `[a, b]`. -/
theorem exists_eq_withDensity_exp_of_smul_le_of_le_smul [SigmaFinite ν] (hab : a ≤ b)
    (ha : ENNReal.ofReal (Real.exp a) • ν ≤ μ) (hb : μ ≤ ENNReal.ofReal (Real.exp b) • ν) :
    ∃ g : α → ℝ, Measurable g ∧ (∀ x, g x ∈ Icc a b) ∧
      μ = ν.withDensity fun x ↦ ENNReal.ofReal (Real.exp (g x)) := by
  have hνμ : ν ≪ μ := Measure.absolutelyContinuous_of_le_smul (le_smul_of_smul_le ha)
  have hμν : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hb
  have : SigmaFinite μ := Measure.sigmaFinite_of_le ((Real.exp b).toNNReal • ν) hb
  refine ⟨fun x ↦ projIcc a b hab (llr μ ν x),
    (continuous_subtypeVal.comp continuous_projIcc).measurable.comp (measurable_llr μ ν),
    fun x ↦ (projIcc a b hab _).property, ?_⟩
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ν hμν]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_llr_mem_Icc_of_smul_le_of_le_smul ha hb, exp_llr_of_ac' μ ν hνμ,
    Measure.rnDeriv_ne_top μ ν] with x h₁ h₂ h₃
  rw [projIcc_of_mem hab h₁, h₂, ENNReal.ofReal_toReal h₃]

/-- Two exponential densities against the same measure `ρ` whose exponents differ by a function with
values in `[a, b]` define comparable measures. -/
theorem smul_le_and_le_smul_withDensity_exp {ρ : Measure α} {f g : α → ℝ}
    (h : ∀ᵐ x ∂ρ, g x - f x ∈ Icc a b) :
    ENNReal.ofReal (Real.exp a) • ρ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (f x))) ≤
        ρ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (g x))) ∧
      ρ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (g x))) ≤
        ENNReal.ofReal (Real.exp b) • ρ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (f x)) := by
  simp_rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  constructor <;> refine withDensity_mono (h.mono fun x hx ↦ ?_) <;>
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] <;>
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [hx.1, hx.2]))

/-- Tilting a finite measure by a function with values in `[a, b]` gives a comparable measure. The
normalising constant `log ∫ exp f` shifts both exponents, so their difference is still `b - a`. -/
theorem smul_le_and_le_smul_tilted [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : AEMeasurable f μ) (h : ∀ᵐ x ∂μ, f x ∈ Icc a b) :
    ENNReal.ofReal (Real.exp (a - Real.log (∫ x, Real.exp (f x) ∂μ))) • μ ≤ μ.tilted f ∧
      μ.tilted f ≤ ENNReal.ofReal (Real.exp (b - Real.log (∫ x, Real.exp (f x) ∂μ))) • μ := by
  rcases eq_zero_or_neZero μ with rfl | _
  · simp
  have hZ : 0 < ∫ x, Real.exp (f x) ∂μ := integral_exp_pos <|
    .of_mem_Icc (Real.exp a) (Real.exp b) (by fun_prop) <| h.mono fun x hx ↦
      ⟨Real.exp_le_exp.2 hx.1, Real.exp_le_exp.2 hx.2⟩
  have hexp : μ.tilted f = μ.withDensity fun x ↦
      ENNReal.ofReal (Real.exp (f x - Real.log (∫ x, Real.exp (f x) ∂μ))) := by
    simp_rw [Measure.tilted, Real.exp_sub, Real.exp_log hZ]
  rw [hexp]
  simpa using smul_le_and_le_smul_withDensity_exp (ρ := μ) (f := 0)
    (g := fun x ↦ f x - Real.log (∫ x, Real.exp (f x) ∂μ))
    (a := a - Real.log (∫ x, Real.exp (f x) ∂μ)) (b := b - Real.log (∫ x, Real.exp (f x) ∂μ))
    (h.mono fun x hx ↦ by simpa using hx)

/-- **Comparable measures are close in total variation.** If `exp (-t) • ν ≤ μ ≤ exp t • ν`,
then the total variation distance of `μ` and `ν` is at most `tanh (t / 2)` times the sum of their
masses. -/
theorem tvDist_le_tanh_mul_of_smul_le_of_le_smul
    (h₁ : ENNReal.ofReal (Real.exp (-t)) • ν ≤ μ) (h₂ : μ ≤ ENNReal.ofReal (Real.exp t) • ν) :
    tvDist μ ν ≤ Real.tanh (t / 2) * (μ.real univ + ν.real univ) := by
  have h₁' := le_smul_of_smul_le h₁
  rw [neg_neg] at h₁'
  by_cases hν : IsFiniteMeasure ν
  swap
  · -- Both measures are infinite, and both sides are `0`.
    have hμ : ¬IsFiniteMeasure μ := fun _ ↦
      hν (isFiniteMeasure_of_le ((Real.exp t).toNNReal • μ) h₁')
    rw [not_isFiniteMeasure_iff] at hμ
    simp [tvDist_of_not_isFiniteMeasure_right hν, measureReal_def, hμ,
      not_isFiniteMeasure_iff.1 hν]
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le ((Real.exp t).toNNReal • ν) h₂
  -- `x ≤ exp t * y` means `x - y ≤ tanh (t / 2) * (x + y)`.
  have key {x y : ℝ} (h : x ≤ Real.exp t * y) : x - y ≤ Real.tanh (t / 2) * (x + y) := by
    have hexp : Real.exp t * (1 - Real.tanh (t / 2)) = 1 + Real.tanh (t / 2) := by
      rw [Real.one_sub_tanh, Real.one_add_tanh, ← mul_div_assoc, ← Real.exp_add]
      ring_nf
    linear_combination mul_le_mul_of_nonneg_left h (sub_nonneg.2 (Real.tanh_lt_one (t / 2)).le) +
      y * hexp
  have hreal {m₁ m₂ : Measure α} [IsFiniteMeasure m₂] (h : m₁ ≤ (Real.exp t).toNNReal • m₂)
      (s : Set α) : m₁.real s ≤ Real.exp t * m₂.real s := by
    have := ENNReal.toReal_mono (measure_ne_top ((Real.exp t).toNNReal • m₂) s) (h s)
    rwa [← measureReal_def, ← measureReal_def, measureReal_nnreal_smul_apply,
      Real.coe_toNNReal _ (Real.exp_pos t).le] at this
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  rw [hs.tvDist_eq, ← measureReal_add_measureReal_compl hs.measurableSet (μ := μ),
    ← measureReal_add_measureReal_compl hs.measurableSet (μ := ν)]
  linarith [key (hreal h₁' s), key (hreal h₂ sᶜ)]

/-- **A reverse Pinsker inequality.** If `exp (-t) • ν ≤ μ ≤ exp t • ν` for a finite measure `ν`,
then the relative entropies of `μ` and `ν` with respect to each other have sum at most
`t * tvDist μ ν`. -/
theorem klDiv_add_klDiv_le_ofReal_mul_tvDist [IsFiniteMeasure ν]
    (h₁ : ENNReal.ofReal (Real.exp (-t)) • ν ≤ μ) (h₂ : μ ≤ ENNReal.ofReal (Real.exp t) • ν) :
    klDiv μ ν + klDiv ν μ ≤ ENNReal.ofReal (t * tvDist μ ν) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le ((Real.exp t).toNNReal • ν) h₂
  have hνμ : ν ≪ μ := Measure.absolutelyContinuous_of_le_smul (le_smul_of_smul_le h₁)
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
