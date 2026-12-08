/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Kernel.Tilted

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Exponential tilts of composition-products

An exponential tilt of a composition-product `μ ⊗ₘ κ` by a potential that splits as
`(s, t) ↦ a t + b s` is again a composition-product: its base is the first marginal of the tilted
measure, and its kernel tilts every fibre `κ s` by `a` and normalizes it. This is the measure
theoretic content of the statement that conditioning an exponential family on part of its
sufficient statistic gives an exponential family.

## Main statements

* `MeasureTheory.Measure.ae_integral_exp_pos_compProd`: an integrable joint exponential weight
  gives positive fibre normalizers almost everywhere under the composition-product.

* `MeasureTheory.Measure.ae_integral_exp_pos_fst_tilted_compProd`: the fibre normalizer is positive
  almost everywhere under the tilted first marginal.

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

namespace MeasureTheory.Measure

/-- An integrable joint exponential weight has positive fibre normalizers almost everywhere
under the composition-product. -/
theorem ae_integral_exp_pos_compProd (μ : Measure α) [SFinite μ]
    (κ : Kernel α β) [IsSFiniteKernel κ] {a : β → ℝ} {b : α → ℝ}
    (ha : Measurable a)
    (hint : Integrable (fun p : α × β ↦ exp (a p.2 + b p.1)) (μ ⊗ₘ κ)) :
    ∀ᵐ p ∂μ ⊗ₘ κ, 0 < ∫ t, exp (a t) ∂κ p.1 := by
  have hZm := (ha.exp.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  refine ae_compProd_of_ae_ae (measurable_fst (measurableSet_lt measurable_const hZm)) ?_
  filter_upwards [((integrable_compProd_iff hint.aestronglyMeasurable).1 hint).1] with s hs
  rcases eq_zero_or_neZero (κ s) with h0 | _
  · simp [h0]
  have hfib : Integrable (fun t ↦ exp (a t)) (κ s) :=
    (hs.mul_const (exp (-b s))).congr (.of_forall fun t ↦ by
      simp only [← exp_add, add_neg_cancel_right])
  exact .of_forall fun _ ↦ integral_exp_pos hfib

/-- On almost every fibre, the normalized tilt by `a` times the fibre mass
`exp (b s) * ∫ exp a ∂κ s / ∫ exp (a t + b s) ∂(μ ⊗ₘ κ)` is the normalized weight of the tilt of
`μ ⊗ₘ κ` by `a t + b s`. -/
private theorem ae_compProd_ofReal_exp_div_eq_mul (μ : Measure α) [SFinite μ]
    (κ : Kernel α β) [IsSFiniteKernel κ] {a : β → ℝ}
    {b : α → ℝ} (ha : Measurable a)
    (hint : Integrable (fun p : α × β ↦ exp (a p.2 + b p.1)) (μ ⊗ₘ κ)) :
    ∀ᵐ p ∂μ ⊗ₘ κ, ENNReal.ofReal (exp (a p.2 + b p.1) / ∫ q, exp (a q.2 + b q.1) ∂μ ⊗ₘ κ) =
      ENNReal.ofReal (exp (a p.2 - log (∫ t, exp (a t) ∂κ p.1))) *
        ENNReal.ofReal (exp (b p.1) * (∫ t, exp (a t) ∂κ p.1) /
          ∫ q, exp (a q.2 + b q.1) ∂μ ⊗ₘ κ) := by
  filter_upwards [ae_integral_exp_pos_compProd μ κ ha hint] with p hZ
  rw [← ENNReal.ofReal_mul (exp_pos _).le, exp_sub, exp_log hZ, exp_add]
  congr 1
  field_simp

private theorem tilted_compProd_eq_fst_compProd_of_measurable (μ : Measure α) (κ : Kernel α β)
    [IsSFiniteKernel κ] {a : β → ℝ} {b : α → ℝ} (ha : Measurable a) (hb : Measurable b) :
    (μ ⊗ₘ κ).tilted (fun p ↦ a p.2 + b p.1) =
      ((μ ⊗ₘ κ).tilted fun p ↦ a p.2 + b p.1).fst ⊗ₘ
        κ.expTilt a := by
  by_cases hμ : SFinite μ
  swap
  · simp [compProd_of_not_sfinite _ _ hμ]
  by_cases hint : Integrable (fun p : α × β ↦ exp (a p.2 + b p.1)) (μ ⊗ₘ κ)
  swap
  · simp [tilted_of_not_integrable hint]
  set I := ∫ q, exp (a q.2 + b q.1) ∂μ ⊗ₘ κ
  set m : α → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (exp (b s) * (∫ t, exp (a t) ∂κ s) / I) with hm
  have hmm : Measurable m :=
    ((hb.exp.mul (ha.exp.stronglyMeasurable.integral_kernel (κ := κ)).measurable).div_const
      I).ennreal_ofReal
  -- the tilted measure is the composition-product of `μ.withDensity m` with the fibre tilt
  have hP : (μ ⊗ₘ κ).tilted (fun p ↦ a p.2 + b p.1) = μ.withDensity m ⊗ₘ
      κ.expTilt a := by
    have : IsSFiniteKernel (κ.withDensity fun s t ↦
        ENNReal.ofReal (exp (a t - log (∫ t', exp (a t') ∂κ s)))) :=
      Kernel.IsSFiniteKernel.withDensity κ fun _ _ ↦ ENNReal.ofReal_ne_top
    rw [Kernel.expTilt_def, withDensity_compProd_withDensity hmm
      (κ.measurable_uncurry_ofReal_exp_sub_log_integral ha), Measure.tilted]
    exact withDensity_congr_ae <| (ae_compProd_ofReal_exp_div_eq_mul μ κ ha hint).mono
      fun p hp ↦ hp.trans (mul_comm _ _)
  rw [hP, fst_compProd_of_ae_apply_univ _ (κ.expTilt a)]
  rw [ae_withDensity_iff hmm]
  refine .of_forall fun s hs ↦ κ.expTilt_apply_univ ha fun hZ ↦ hs ?_
  simp [hm, hZ]

/-- The fibre normalizer is positive almost everywhere under the tilted first marginal.
In particular the exponential weight is integrable and the fibre is nonzero there; outside the
integrable case the tilted measure vanishes, so the assertion is vacuous. -/
theorem ae_integral_exp_pos_fst_tilted_compProd (μ : Measure α) (κ : Kernel α β)
    {a : β → ℝ} (ha : Measurable a) (b : α → ℝ) :
    ∀ᵐ s ∂((μ ⊗ₘ κ).tilted fun p ↦ a p.2 + b p.1).fst,
      0 < ∫ t, exp (a t) ∂κ s := by
  by_cases hμ : SFinite μ
  swap
  · simp [compProd_of_not_sfinite _ _ hμ]
  by_cases hκ : IsSFiniteKernel κ
  swap
  · simp [compProd_of_not_isSFiniteKernel _ _ hκ]
  by_cases hint : Integrable (fun p : α × β ↦ exp (a p.2 + b p.1)) (μ ⊗ₘ κ)
  swap
  · simp [tilted_of_not_integrable hint]
  have hZm := (ha.exp.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  rw [fst, ae_map_iff measurable_fst.aemeasurable (measurableSet_lt measurable_const hZm)]
  exact (ae_integral_exp_pos_compProd μ κ ha hint).filter_mono
    (tilted_absolutelyContinuous _ _).ae_le

/-- **Exponential tilt of a composition-product.** Tilting `μ ⊗ₘ κ` by the potential
`(s, t) ↦ a t + b s` gives its tilted first marginal composed with the fibrewise normalized tilt
`s ↦ exp (a t - log ∫ exp a ∂κ s) • κ s` of the kernel. When `exp (a t + b s)` is not
`μ ⊗ₘ κ`-integrable, both sides are `0`. -/
theorem tilted_compProd_eq_fst_compProd (μ : Measure α) (κ : Kernel α β)
    [IsSFiniteKernel κ] {a : β → ℝ} {b : α → ℝ} (ha : Measurable a) (hb : AEMeasurable b μ) :
    (μ ⊗ₘ κ).tilted (fun p ↦ a p.2 + b p.1) =
      ((μ ⊗ₘ κ).tilted fun p ↦ a p.2 + b p.1).fst ⊗ₘ κ.expTilt a := by
  have hbb := (μ.quasiMeasurePreserving_fst_compProd κ).ae_eq_comp hb.ae_eq_mk
  have ht : (μ ⊗ₘ κ).tilted (fun p ↦ a p.2 + b p.1) =
      (μ ⊗ₘ κ).tilted (fun p ↦ a p.2 + hb.mk b p.1) :=
    tilted_congr (hbb.mono fun p hp ↦ congrArg (fun r ↦ a p.2 + r) hp)
  rw [ht]
  exact tilted_compProd_eq_fst_compProd_of_measurable μ κ ha hb.measurable_mk

end MeasureTheory.Measure
