/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.MeasureTheory.Integral.EReal.Basic
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Integral.EReal.Jensen

/-!
# Geometric means of functions with values in `[0, ∞]`

The *geometric mean* of a function `f` with values in `[0, ∞]`, for a probability measure `ν`, is
`exp (∫ log f dν)`. Here `∫ log f dν` is the integral `MeasureTheory.erealIntegral` of an
extended-real function, which is always defined; the geometric mean is `0` as soon as the negative
part of `log f` has infinite integral.

The main result is that geometric means are superadditive, also for a continuous family of
functions: the integral over `x` of the geometric means of the functions `f (x, ·)` is at most the
geometric mean of the function `y ↦ ∫⁻ x, f (x, y) ∂μ`. For the counting measure on two points it is
the inequality `G(f) + G(g) ≤ G(f + g)`. This is the form of Hölder's inequality for a continuous
family of exponents: for a measure `ν` with finite support, it is Hölder's inequality for a finite
product of functions.

## Main statements

* `MeasureTheory.erealIntegral_log_mul`: the integral of `log (f * g)` is the sum of the integrals
  of `log f` and `log g`, if neither is `⊥`.
* `MeasureTheory.erealIntegral_log_le_add_log_lintegral_div`: the bound
  `∫ log f ≤ ∫ log g + log ∫⁻ f / g`, a form of Jensen's inequality relative to `g`.
* `MeasureTheory.lintegral_exp_erealIntegral_log_le`: superadditivity of geometric means.

## References

* G. H. Hardy, J. E. Littlewood, G. Pólya, *Inequalities*, Cambridge University Press, 2nd edition
  (1952), Chapter VI.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} {f g : α → ℝ≥0∞}

/-- For `x` and `y` different from `⊥`, the positive and negative parts of `x + y`, `x` and `y`
satisfy the identity which expresses `(x + y)⁺ - (x + y)⁻ = (x⁺ - x⁻) + (y⁺ - y⁻)` without
differences. -/
private theorem toENNReal_add_add_neg_add_neg {x y : EReal} (hx : x ≠ ⊥) (hy : y ≠ ⊥) :
    (x + y).toENNReal + ((-x).toENNReal + (-y).toENNReal) =
      x.toENNReal + y.toENNReal + (-(x + y)).toENNReal := by
  induction x with
  | bot => exact absurd rfl hx
  | top => simp [EReal.top_add_of_ne_bot hy]
  | coe a =>
    induction y with
    | bot => exact absurd rfl hy
    | top => simp
    | coe b =>
      simp only [← EReal.coe_add, ← EReal.coe_neg, EReal.real_coe_toENNReal]
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
      repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      simp only [ENNReal.toReal_ofReal']
      grind

/-- The integral of `log (f * g)` is the sum of the integrals of `log f` and `log g`, if neither of
the two is `⊥`. The two integrals may be `⊤`. -/
theorem erealIntegral_log_mul (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hf_bot : erealIntegral μ (fun x ↦ ENNReal.log (f x)) ≠ ⊥)
    (hg_bot : erealIntegral μ (fun x ↦ ENNReal.log (g x)) ≠ ⊥) :
    erealIntegral μ (fun x ↦ ENNReal.log (f x * g x)) =
      erealIntegral μ (fun x ↦ ENNReal.log (f x)) +
        erealIntegral μ (fun x ↦ ENNReal.log (g x)) := by
  have hF : AEMeasurable (fun x ↦ ENNReal.log (f x)) μ := by fun_prop
  have hG : AEMeasurable (fun x ↦ ENNReal.log (g x)) μ := by fun_prop
  have hF_neg : AEMeasurable (fun x ↦ (-ENNReal.log (f x)).toENNReal) μ := hF.neg.ereal_toENNReal
  have hF' := erealIntegral_eq_bot_iff.not.1 hf_bot
  have hG' := erealIntegral_eq_bot_iff.not.1 hg_bot
  have h_bot : ∀ᵐ x ∂μ, ENNReal.log (f x) ≠ ⊥ ∧ ENNReal.log (g x) ≠ ⊥ :=
    (ae_ne_bot_of_erealIntegral_ne_bot hF hf_bot).and (ae_ne_bot_of_erealIntegral_ne_bot hG hg_bot)
  -- Integrate the identity between the positive and negative parts.
  have h_eq : ∫⁻ x, (ENNReal.log (f x) + ENNReal.log (g x)).toENNReal ∂μ +
        (∫⁻ x, (-ENNReal.log (f x)).toENNReal ∂μ + ∫⁻ x, (-ENNReal.log (g x)).toENNReal ∂μ) =
      ∫⁻ x, (ENNReal.log (f x)).toENNReal ∂μ + ∫⁻ x, (ENNReal.log (g x)).toENNReal ∂μ +
        ∫⁻ x, (-(ENNReal.log (f x) + ENNReal.log (g x))).toENNReal ∂μ := by
    rw [← lintegral_add_left' hF_neg, ← lintegral_add_left' hF.ereal_toENNReal,
      ← lintegral_add_right' _ (by fun_prop), ← lintegral_add_left' (by fun_prop)]
    exact lintegral_congr_ae (h_bot.mono fun x hx ↦ toENNReal_add_add_neg_add_neg hx.1 hx.2)
  -- The negative part of the sum has finite integral.
  have h_neg : ∫⁻ x, (-(ENNReal.log (f x) + ENNReal.log (g x))).toENNReal ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hF', hG'⟩) ?_
    rw [← lintegral_add_left' hF_neg]
    refine lintegral_mono_ae (h_bot.mono fun x hx ↦ ?_)
    rw [EReal.neg_add (.inl hx.1) (.inr hx.2), sub_eq_add_neg]
    exact EReal.toENNReal_add_le
  simp_rw [ENNReal.log_mul_add, erealIntegral_def]
  rw [← EReal.add_sub_add_comm (.inl (EReal.coe_ennreal_ne_bot _)) (.inl (by simpa using hF')),
    ← EReal.coe_ennreal_add, ← EReal.coe_ennreal_add]
  exact le_antisymm
    ((EReal.coe_ennreal_sub_le_coe_ennreal_sub_iff (.inl (ENNReal.add_ne_top.2 ⟨hF', hG'⟩))).2
      h_eq.le)
    ((EReal.coe_ennreal_sub_le_coe_ennreal_sub_iff (.inl h_neg)).2 h_eq.ge)

/-- The negative part of `log b` is at most the sum of that of `log a` and of the quotient `a / b`,
if this quotient is finite. -/
private theorem toENNReal_neg_log_le_add_div {a b : ℝ≥0∞} (h : a / b ≠ ∞) :
    (-ENNReal.log b).toENNReal ≤ (-ENNReal.log a).toENNReal + a / b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rcases eq_or_ne b 0 with rfl | hb0
  · simp [ENNReal.div_zero ha0] at h
  rcases eq_or_ne b ∞ with rfl | hb
  · simp
  have ha : a ≠ ∞ := by
    rintro rfl
    exact h (ENNReal.top_div_of_ne_top hb)
  have ha' := ENNReal.toReal_pos ha0 ha
  have hb' := ENNReal.toReal_pos hb0 hb
  rw [ENNReal.log_pos_real ha0 ha, ENNReal.log_pos_real hb0 hb, ← EReal.coe_neg, ← EReal.coe_neg,
    EReal.real_coe_toENNReal, EReal.real_coe_toENNReal, ← ENNReal.ofReal_toReal h,
    ENNReal.toReal_div]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  have := Real.log_le_self (div_pos ha' hb').le
  rw [Real.log_div ha'.ne' hb'.ne'] at this
  linarith

/-- For a probability measure `μ`, `∫ log f` is at most `∫ log g + log ∫⁻ f / g`. This is Jensen's
inequality for the quotient `f / g`, without a restriction on the zeros and infinities of `f` and
`g`: it is enough that `∫ log g ≠ ⊤` and that the integral of the quotient, with the convention
`a / 0 = ∞` for `a ≠ 0`, is finite. -/
theorem erealIntegral_log_le_add_log_lintegral_div [IsProbabilityMeasure μ]
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hg_top : erealIntegral μ (fun x ↦ ENNReal.log (g x)) ≠ ⊤) (hfg : ∫⁻ x, f x / g x ∂μ ≠ ∞) :
    erealIntegral μ (fun x ↦ ENNReal.log (f x)) ≤
      erealIntegral μ (fun x ↦ ENNReal.log (g x)) + ENNReal.log (∫⁻ x, f x / g x ∂μ) := by
  have hq : AEMeasurable (fun x ↦ f x / g x) μ := hf.div hg
  by_cases hf_bot : erealIntegral μ (fun x ↦ ENNReal.log (f x)) = ⊥
  · simp [hf_bot]
  -- The negative part of `log g` is at most the sum of that of `log f` and of the quotient.
  have hg_bot : erealIntegral μ (fun x ↦ ENNReal.log (g x)) ≠ ⊥ := by
    rw [erealIntegral_eq_bot_iff] at hf_bot
    refine erealIntegral_eq_bot_iff.not.2 ?_
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hf_bot, hfg⟩) ?_
    rw [← lintegral_add_right' _ hq]
    refine lintegral_mono_ae ((ae_lt_top' hq hfg).mono fun x hx ↦
      toENNReal_neg_log_le_add_div hx.ne)
  have hinv : erealIntegral μ (fun x ↦ ENNReal.log (g x)⁻¹) =
      -erealIntegral μ (fun x ↦ ENNReal.log (g x)) := by
    simp_rw [ENNReal.log_inv]
    exact erealIntegral_neg hg_bot
  have h := erealIntegral_log_mul hf hg.inv hf_bot (by simpa [hinv] using hg_top)
  have hJ := erealIntegral_log_le_log_lintegral hq
  simp only [Pi.inv_apply, ← div_eq_mul_inv] at h
  rw [h, hinv, ← sub_eq_add_neg, EReal.sub_le_iff_le_add (.inl hg_bot) (.inl hg_top)] at hJ
  rwa [add_comm]

/-- **Superadditivity of geometric means.** Let `ν` be a probability measure and `f` a measurable
function on a product, with values in `[0, ∞]`. The integral over `x` of the geometric mean
`exp (∫ log f (x, y) ∂ν)` is at most the geometric mean of `y ↦ ∫⁻ x, f (x, y) ∂μ`. This is Hölder's
inequality for a continuous family of exponents. -/
theorem lintegral_exp_erealIntegral_log_le [SFinite μ] [IsProbabilityMeasure ν]
    {f : α × β → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, EReal.exp (erealIntegral ν (fun y ↦ ENNReal.log (f (x, y)))) ∂μ ≤
      EReal.exp (erealIntegral ν (fun y ↦ ENNReal.log (∫⁻ x, f (x, y) ∂μ))) := by
  set g : β → ℝ≥0∞ := fun y ↦ ∫⁻ x, f (x, y) ∂μ
  have hg : Measurable g := hf.lintegral_prod_left'
  by_cases hg_top : erealIntegral ν (fun y ↦ ENNReal.log (g y)) = ⊤
  · exact le_top.trans_eq (by rw [hg_top, EReal.exp_top])
  have hq : Measurable fun p : α × β ↦ f p / g p.2 := by fun_prop
  -- The integral over `x` of the quotients `f (x, y) / g y` is at most `1`.
  have h_one : ∫⁻ x, ∫⁻ y, f (x, y) / g y ∂ν ∂μ ≤ 1 := by
    rw [lintegral_lintegral_swap hq.aemeasurable]
    calc ∫⁻ y, ∫⁻ x, f (x, y) / g y ∂μ ∂ν
      _ = ∫⁻ y, g y / g y ∂ν := by
        simp_rw [div_eq_mul_inv]
        exact lintegral_congr fun y ↦ lintegral_mul_const _ (by fun_prop)
      _ ≤ ∫⁻ _, 1 ∂ν := lintegral_mono fun y ↦ ENNReal.div_self_le_one
      _ = 1 := by simp
  have hq' : Measurable fun x ↦ ∫⁻ y, f (x, y) / g y ∂ν := hq.lintegral_prod_right'
  calc ∫⁻ x, EReal.exp (erealIntegral ν (fun y ↦ ENNReal.log (f (x, y)))) ∂μ
    _ ≤ ∫⁻ x, EReal.exp (erealIntegral ν (fun y ↦ ENNReal.log (g y))) *
          ∫⁻ y, f (x, y) / g y ∂ν ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_lt_top hq' (h_one.trans_lt ENNReal.one_lt_top).ne] with x hx
      rw [← ENNReal.exp_log (∫⁻ y, f (x, y) / g y ∂ν), ← EReal.exp_add]
      exact EReal.exp_monotone (erealIntegral_log_le_add_log_lintegral_div (by fun_prop)
        hg.aemeasurable hg_top hx.ne)
    _ = EReal.exp (erealIntegral ν (fun y ↦ ENNReal.log (g y))) *
          ∫⁻ x, ∫⁻ y, f (x, y) / g y ∂ν ∂μ := lintegral_const_mul _ hq'
    _ ≤ EReal.exp (erealIntegral ν (fun y ↦ ENNReal.log (g y))) := mul_le_of_le_one_right' h_one

end MeasureTheory
