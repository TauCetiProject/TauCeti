/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.WithDensity

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Exponential tilts of composition-products

An exponential tilt of a composition-product `μ ⊗ₘ κ` by a potential that splits as
`(s, t) ↦ a t + b s` is again a composition-product: its base is the first marginal of the tilted
measure, and its kernel tilts every fibre `κ s` by `a` and normalizes it. This is the measure
theoretic content of the statement that conditioning an exponential family on part of its
sufficient statistic gives an exponential family.

## Main statements

* `ProbabilityTheory.Kernel.isSFiniteKernel_withDensity_ofReal`: an s-finite kernel with a real
  density is s-finite.
* `ProbabilityTheory.Kernel.measurable_integral_exp` and
  `ProbabilityTheory.Kernel.measurable_uncurry_ofReal_exp_sub_log_integral`: the normalizer and
  the density of the fibrewise normalized tilt of a kernel are measurable.
* `ProbabilityTheory.Kernel.withDensity_exp_sub_log_integral_apply`: on a fibre with an
  integrable weight, the fibrewise normalized tilt is Mathlib's `(κ s).tilted a`;
  `ProbabilityTheory.Kernel.withDensity_exp_sub_log_integral_apply_univ`: it has mass one on
  every fibre with a nonzero normalizer.
* `MeasureTheory.Measure.tilted_compProd_eq_fst_compProd`: tilting `μ ⊗ₘ κ` by `a t + b s`
  gives its tilted first marginal composed with the fibrewise normalized tilt
  `s ↦ exp (a t - log ∫ exp a ∂κ s) • κ s` of the kernel.

The main statement is adapted from B. Braams, `lean-CKSD`
(https://github.com/bjbraams/lean-CKSD).
-/

public section

open MeasureTheory ProbabilityTheory Real

open scoped ENNReal

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

namespace ProbabilityTheory.Kernel

/-- A kernel with a real density, read through `ENNReal.ofReal`, inherits s-finiteness. -/
instance isSFiniteKernel_withDensity_ofReal (κ : Kernel α β) [IsSFiniteKernel κ]
    (f : α → β → ℝ) :
    IsSFiniteKernel (κ.withDensity fun s t ↦ ENNReal.ofReal (f s t)) :=
  Kernel.IsSFiniteKernel.withDensity κ fun _ _ ↦ ENNReal.ofReal_ne_top

/-- The normalizer `s ↦ ∫ exp (a t) ∂κ s` of the fibrewise tilt of a kernel by a measurable
potential `a` is measurable. -/
theorem measurable_integral_exp (κ : Kernel α β) {a : β → ℝ} (ha : Measurable a) :
    Measurable fun s ↦ ∫ t, exp (a t) ∂κ s :=
  (ha.exp.stronglyMeasurable.integral_kernel (κ := κ)).measurable

/-- The density `(s, t) ↦ exp (a t - log ∫ exp a ∂κ s)` of the fibrewise normalized tilt of a
kernel by a measurable potential `a` is jointly measurable. -/
theorem measurable_uncurry_ofReal_exp_sub_log_integral (κ : Kernel α β) {a : β → ℝ}
    (ha : Measurable a) :
    Measurable (Function.uncurry fun s t ↦
      ENNReal.ofReal (exp (a t - log (∫ t', exp (a t') ∂κ s)))) :=
  ((ha.comp measurable_snd).sub
    ((κ.measurable_integral_exp ha).comp measurable_fst).log).exp.ennreal_ofReal

/-- On a fibre where `exp ∘ a` is integrable, the fibrewise normalized tilt of a kernel by `a` is
Mathlib's normalized tilt `(κ s).tilted a`. -/
theorem withDensity_exp_sub_log_integral_apply (κ : Kernel α β) [IsSFiniteKernel κ]
    {a : β → ℝ} (ha : Measurable a) {s : α} (hint : Integrable (fun t ↦ exp (a t)) (κ s)) :
    κ.withDensity (fun s t ↦ ENNReal.ofReal (exp (a t - log (∫ t', exp (a t') ∂κ s)))) s =
      (κ s).tilted a := by
  rw [Kernel.withDensity_apply _ (κ.measurable_uncurry_ofReal_exp_sub_log_integral ha),
    Measure.tilted]
  rcases eq_zero_or_neZero (κ s) with h0 | _
  · simp [h0]
  simp_rw [exp_sub, exp_log (integral_exp_pos hint)]

/-- The fibrewise normalized tilt of a kernel has mass one on every fibre with a nonzero
normalizing integral. -/
theorem withDensity_exp_sub_log_integral_apply_univ (κ : Kernel α β) [IsSFiniteKernel κ]
    {a : β → ℝ} (ha : Measurable a) {s : α} (hs : ∫ t, exp (a t) ∂κ s ≠ 0) :
    κ.withDensity (fun s t ↦ ENNReal.ofReal (exp (a t - log (∫ t', exp (a t') ∂κ s)))) s
      Set.univ = 1 := by
  have hint : Integrable (fun t ↦ exp (a t)) (κ s) := by
    by_contra h
    exact hs (integral_undef h)
  have : NeZero (κ s) := ⟨fun h0 ↦ hs (by simp [h0])⟩
  have := isProbabilityMeasure_tilted hint
  rw [κ.withDensity_exp_sub_log_integral_apply ha hint, measure_univ]

end ProbabilityTheory.Kernel

namespace MeasureTheory.Measure

/-- On almost every fibre, the normalized tilt by `a` times the fibre mass
`exp (b s) * ∫ exp a ∂κ s / ∫ exp (a t + b s) ∂(μ ⊗ₘ κ)` is the normalized weight of the tilt of
`μ ⊗ₘ κ` by `a t + b s`. -/
private theorem ae_compProd_ofReal_exp_div_eq_mul (μ : Measure α) (κ : Kernel α β) {a : β → ℝ}
    {b : α → ℝ} (ha : Measurable a) (hb : Measurable b) :
    ∀ᵐ p ∂μ ⊗ₘ κ, ENNReal.ofReal (exp (a p.2 + b p.1) / ∫ q, exp (a q.2 + b q.1) ∂μ ⊗ₘ κ) =
      ENNReal.ofReal (exp (a p.2 - log (∫ t, exp (a t) ∂κ p.1))) *
        ENNReal.ofReal (exp (b p.1) * (∫ t, exp (a t) ∂κ p.1) /
          ∫ q, exp (a q.2 + b q.1) ∂μ ⊗ₘ κ) := by
  have hZm := κ.measurable_integral_exp ha
  by_cases hμ : SFinite μ
  swap
  · simp [compProd_of_not_sfinite _ _ hμ]
  by_cases hκ : IsSFiniteKernel κ
  swap
  · simp [compProd_of_not_isSFiniteKernel _ _ hκ]
  by_cases hint : Integrable (fun p : α × β ↦ exp (a p.2 + b p.1)) (μ ⊗ₘ κ)
  swap
  · simp [integral_undef hint]
  refine ae_compProd_of_ae_ae (measurableSet_eq_fun
    (((ha.comp measurable_snd).add (hb.comp measurable_fst)).exp.div_const _).ennreal_ofReal
    ((κ.measurable_uncurry_ofReal_exp_sub_log_integral ha).mul
      (((hb.comp measurable_fst).exp.mul (hZm.comp measurable_fst)).div_const _).ennreal_ofReal))
    ?_
  filter_upwards [((integrable_compProd_iff hint.aestronglyMeasurable).1 hint).1] with s hs
  rcases eq_zero_or_neZero (κ s) with h0 | _
  · simp [h0]
  have hfib : Integrable (fun t ↦ exp (a t)) (κ s) :=
    (hs.mul_const (exp (-b s))).congr (.of_forall fun t ↦ by
      simp only [← exp_add, add_neg_cancel_right])
  refine .of_forall fun t ↦ ?_
  have hZ := integral_exp_pos hfib
  rw [← ENNReal.ofReal_mul (exp_pos _).le, exp_sub, exp_log hZ, exp_add]
  congr 1
  field_simp

/-- **Exponential tilt of a composition-product.** Tilting `μ ⊗ₘ κ` by the potential
`(s, t) ↦ a t + b s` gives its tilted first marginal composed with the fibrewise normalized tilt
`s ↦ exp (a t - log ∫ exp a ∂κ s) • κ s` of the kernel. When `exp (a t + b s)` is not
`μ ⊗ₘ κ`-integrable, both sides are `0`. -/
theorem tilted_compProd_eq_fst_compProd (μ : Measure α) (κ : Kernel α β)
    [IsSFiniteKernel κ] {a : β → ℝ} {b : α → ℝ} (ha : Measurable a) (hb : Measurable b) :
    (μ ⊗ₘ κ).tilted (fun p ↦ a p.2 + b p.1) =
      ((μ ⊗ₘ κ).tilted fun p ↦ a p.2 + b p.1).fst ⊗ₘ
        κ.withDensity fun s t ↦ ENNReal.ofReal (exp (a t - log (∫ t', exp (a t') ∂κ s))) := by
  by_cases hμ : SFinite μ
  swap
  · simp [compProd_of_not_sfinite _ _ hμ]
  by_cases hint : Integrable (fun p : α × β ↦ exp (a p.2 + b p.1)) (μ ⊗ₘ κ)
  swap
  · simp [tilted_of_not_integrable hint]
  set I := ∫ q, exp (a q.2 + b q.1) ∂μ ⊗ₘ κ
  set m : α → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (exp (b s) * (∫ t, exp (a t) ∂κ s) / I) with hm
  have hmm : Measurable m :=
    ((hb.exp.mul (κ.measurable_integral_exp ha)).div_const I).ennreal_ofReal
  have hdm := κ.measurable_uncurry_ofReal_exp_sub_log_integral ha
  -- the tilted measure is the composition-product of `μ.withDensity m` with the fibre tilt
  have hP : (μ ⊗ₘ κ).tilted (fun p ↦ a p.2 + b p.1) = μ.withDensity m ⊗ₘ
      κ.withDensity fun s t ↦ ENNReal.ofReal (exp (a t - log (∫ t', exp (a t') ∂κ s))) := by
    rw [withDensity_compProd hmm, compProd_withDensity hdm, Measure.tilted]
    exact (withDensity_congr_ae (ae_compProd_ofReal_exp_div_eq_mul μ κ ha hb)).trans
      (withDensity_mul _ hdm (hmm.comp measurable_fst))
  rw [hP, fst_compProd_of_ae_apply_univ]
  rw [ae_withDensity_iff hmm]
  refine .of_forall fun s hs ↦ κ.withDensity_exp_sub_log_integral_apply_univ ha fun hZ ↦ hs ?_
  simp [hm, hZ]

end MeasureTheory.Measure
