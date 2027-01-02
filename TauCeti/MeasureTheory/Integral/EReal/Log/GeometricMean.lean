/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.MeasureTheory.Integral.EReal.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.MeasureTheory.Integral.EReal.Jensen
import TauCeti.MeasureTheory.Integral.EReal.Linear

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

/-- For a probability measure `μ`, `∫ log f` is at most `∫ log g + log ∫⁻ f / g`, with the
convention `a / 0 = ∞` for `a ≠ 0`. This is Jensen's inequality for the quotient `f / g`, without a
restriction on the zeros and infinities of `f` and `g`: it is enough that the sum on the right is
not of the form `⊥ + ⊤` or `⊤ + ⊥`. -/
theorem erealIntegral_log_le_add_log_lintegral_div [IsProbabilityMeasure μ]
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (h_bot_top : erealIntegral μ (fun x ↦ ENNReal.log (g x)) ≠ ⊥ ∨ ∫⁻ x, f x / g x ∂μ ≠ ∞)
    (h_top_bot : erealIntegral μ (fun x ↦ ENNReal.log (g x)) ≠ ⊤ ∨ ∫⁻ x, f x / g x ∂μ ≠ 0) :
    erealIntegral μ (fun x ↦ ENNReal.log (f x)) ≤
      erealIntegral μ (fun x ↦ ENNReal.log (g x)) + ENNReal.log (∫⁻ x, f x / g x ∂μ) := by
  -- If one of the two summands is `⊤`, then so is the sum.
  by_cases hfg : ∫⁻ x, f x / g x ∂μ = ∞
  · rw [hfg, ENNReal.log_top, EReal.add_top_of_ne_bot (h_bot_top.resolve_right (not_not.2 hfg))]
    exact le_top
  by_cases hg_top : erealIntegral μ (fun x ↦ ENNReal.log (g x)) = ⊤
  · have hfg0 := h_top_bot.resolve_left (not_not.2 hg_top)
    rw [hg_top, EReal.top_add_of_ne_bot (ENNReal.log_eq_bot_iff.not.2 hfg0)]
    exact le_top
  have hq : AEMeasurable (fun x ↦ f x / g x) μ := hf.div hg
  by_cases hf_bot : erealIntegral μ (fun x ↦ ENNReal.log (f x)) = ⊥
  · simp [hf_bot]
  -- The negative part of `log g` is at most the sum of that of `log f` and of the quotient.
  have hg_bot : erealIntegral μ (fun x ↦ ENNReal.log (g x)) ≠ ⊥ := by
    rw [erealIntegral_eq_bot_iff] at hf_bot
    refine erealIntegral_eq_bot_iff.not.2 ?_
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hf_bot, hfg⟩) ?_
    rw [← lintegral_add_right' _ hq]
    exact lintegral_mono fun x ↦ ENNReal.toENNReal_neg_log_le_add_div _ _
  have hJ := erealIntegral_log_le_log_lintegral hq
  simp_rw [div_eq_mul_inv, ENNReal.log_mul_add, ENNReal.log_inv] at hJ
  have hinv : erealIntegral μ (fun x ↦ -ENNReal.log (g x)) =
      -erealIntegral μ (fun x ↦ ENNReal.log (g x)) :=
    erealIntegral_neg (.inr (erealIntegral_eq_bot_iff.not.1 hg_bot))
  rw [erealIntegral_add_of_ne_bot (by fun_prop) (by fun_prop) hf_bot (by simpa [hinv] using hg_top),
    hinv, ← sub_eq_add_neg, EReal.sub_le_iff_le_add (.inl hg_bot) (.inl hg_top)] at hJ
  simpa only [div_eq_mul_inv, add_comm] using hJ

/-- **Superadditivity of geometric means.** Let `ν` be a probability measure and `f` an almost
everywhere measurable function on a product, with values in `[0, ∞]`. The integral over `x` of the
geometric mean `exp (∫ log f (x, y) ∂ν)` is at most the geometric mean of `y ↦ ∫⁻ x, f (x, y) ∂μ`.
This is Hölder's inequality for a continuous family of exponents. -/
theorem lintegral_exp_erealIntegral_log_le [SFinite μ] [IsProbabilityMeasure ν]
    {f : α × β → ℝ≥0∞} (hf : AEMeasurable f (μ.prod ν)) :
    ∫⁻ x, EReal.exp (erealIntegral ν (fun y ↦ ENNReal.log (f (x, y)))) ∂μ ≤
      EReal.exp (erealIntegral ν (fun y ↦ ENNReal.log (∫⁻ x, f (x, y) ∂μ))) := by
  -- Replace `f` by a measurable function.
  wlog hfm : Measurable f generalizing f
  · have h_left : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, f (x, y) = hf.mk f (x, y) :=
      Measure.ae_ae_of_ae_prod hf.ae_eq_mk
    have h_right : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, f (x, y) = hf.mk f (x, y) :=
      Measure.ae_ae_of_ae_prod <|
        Measure.measurePreserving_swap.quasiMeasurePreserving.ae hf.ae_eq_mk
    calc ∫⁻ x, EReal.exp (erealIntegral ν (fun y ↦ ENNReal.log (f (x, y)))) ∂μ
      _ = ∫⁻ x, EReal.exp (erealIntegral ν (fun y ↦ ENNReal.log (hf.mk f (x, y)))) ∂μ :=
        lintegral_congr_ae <| h_left.mono fun x hx ↦
          congrArg EReal.exp (erealIntegral_congr_ae (hx.mono fun y hy ↦ congrArg ENNReal.log hy))
      _ ≤ EReal.exp (erealIntegral ν (fun y ↦ ENNReal.log (∫⁻ x, hf.mk f (x, y) ∂μ))) :=
        this hf.measurable_mk.aemeasurable hf.measurable_mk
      _ = EReal.exp (erealIntegral ν (fun y ↦ ENNReal.log (∫⁻ x, f (x, y) ∂μ))) :=
        congrArg EReal.exp <| erealIntegral_congr_ae <| h_right.mono fun y hy ↦
          congrArg ENNReal.log (lintegral_congr_ae hy).symm
  set g : β → ℝ≥0∞ := fun y ↦ ∫⁻ x, f (x, y) ∂μ
  have hg : Measurable g := hfm.lintegral_prod_left'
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
        hg.aemeasurable (.inr hx.ne) (.inl hg_top))
    _ = EReal.exp (erealIntegral ν (fun y ↦ ENNReal.log (g y))) *
          ∫⁻ x, ∫⁻ y, f (x, y) / g y ∂ν ∂μ := lintegral_const_mul _ hq'
    _ ≤ EReal.exp (erealIntegral ν (fun y ↦ ENNReal.log (g y))) := mul_le_of_le_one_right' h_one

end MeasureTheory
