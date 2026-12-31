/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Convolution.Measure
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrating sliding-window integrals on the line

For `f : ℝ → ℝ≥0∞` and `h : ℝ`, integrating the window integrals `∫⁻ r in Ioc t (t + h), f r`
over all `t` gives `ENNReal.ofReal h * ∫⁻ r, f r`. For `0 ≤ h` this is Tonelli's theorem: the
windows `Ioc t (t + h)` of length `h` cover each point of the line for a set of `t` of length `h`;
for `h < 0` the windows are empty and both sides vanish. Restricted to the starting points
`t ∈ Ioc a (b - h)`, whose windows lie in `Ioc a b`, this bounds the integrated window integrals by
`ENNReal.ofReal h * ∫⁻ r in Ioc a b, f r`.

This is the averaging step that turns pointwise bounds of a difference quotient over a window of
length `h > 0` by `h⁻¹ * ∫⁻ r in Ioc t (t + h), f r` into a bound of its integral by `∫⁻ f`.

## Main results

* `TauCeti.lintegral_setLIntegral_Ioc_add`:
  `∫⁻ t, ∫⁻ r in Ioc t (t + h), f r = ENNReal.ofReal h * ∫⁻ r, f r`.
* `MeasureTheory.Integrable.intervalIntegral_add`: for an integrable `f`, the window integral
  `t ↦ ∫ r in t..t + h, f r` is integrable.
* `TauCeti.norm_sub_inv_smul_integral_le_integral_norm`: a primitive `u` of `v` differs at `t` from
  its mean over the window `[t, t + h]` by at most `∫ r in t..t + h, ‖v r‖`.
* `TauCeti.setLIntegral_setLIntegral_Ioc_add_le`: the windows starting in `Ioc a (b - h)` give at
  most `ENNReal.ofReal h * ∫⁻ r in Ioc a b, f r`.
* `TauCeti.intervalIntegral_add_right_le_of_forall_le`: moving the window `[a, b]` to the right does
  not increase the integral of a real function that does not increase over the length of the window.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- Integrating the integrals of `f` over the sliding windows `Ioc t (t + h)` over all starting
points `t` gives `ENNReal.ofReal h` times the integral of `f`: for `0 ≤ h` this is `h` times the
integral, and for `h < 0` the windows are empty and both sides vanish. -/
theorem lintegral_setLIntegral_Ioc_add {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f) (h : ℝ) :
    ∫⁻ t, ∫⁻ r in Ioc t (t + h), f r = ENNReal.ofReal h * ∫⁻ r, f r := by
  have hmeas : AEMeasurable (Function.uncurry fun t r ↦ (Ioc t (t + h)).indicator f r)
      (volume.prod volume) := by
    have hS : MeasurableSet {q : ℝ × ℝ | q.1 < q.2 ∧ q.2 ≤ q.1 + h} :=
      (measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add_const h))
    convert hf.comp_snd.indicator hS using 1
    ext ⟨t, r⟩
    simp [indicator, mem_Ioc]
  -- The window `Ioc t (t + h)` contains `r` exactly when `t ∈ Ico (r - h) r`.
  have hswap (t r : ℝ) :
      (Ioc t (t + h)).indicator f r = (Ico (r - h) r).indicator (fun _ ↦ f r) t := by
    grind [indicator]
  simp_rw [← lintegral_indicator measurableSet_Ioc]
  rw [lintegral_lintegral_swap hmeas]
  simp_rw [hswap, lintegral_indicator_const measurableSet_Ico, Real.volume_Ico, sub_sub_cancel]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]

/-- The integral of an integrable function over the sliding window from `t` to `t + h` is an
integrable function of `t`. -/
theorem _root_.MeasureTheory.Integrable.intervalIntegral_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : Integrable f) (h : ℝ) :
    Integrable fun t ↦ ∫ r in t..t + h, f r := by
  -- The window integral is the convolution of `f` with Lebesgue measure on `(-h, 0]`, or minus that
  -- on `(0, -h]` when `h < 0`.
  refine ((hf.integral_comp_sub (volume.restrict (Ioc (-h) 0))).sub
    (hf.integral_comp_sub (volume.restrict (Ioc 0 (-h))))).congr (.of_forall fun t ↦ ?_)
  have hsub := intervalIntegral.integral_comp_sub_left (a := -h) (b := 0) f t
  rw [sub_zero, sub_neg_eq_add] at hsub
  exact hsub

/-- If `u` is a primitive of `v` on `[t, t + h]`, then `u t` differs from the mean of `u` over the
window `[t, t + h]` by at most the integral of `‖v‖` over the window. -/
theorem norm_sub_inv_smul_integral_le_integral_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {u v : ℝ → E} {t h : ℝ} (hh : 0 < h)
    (hv : IntervalIntegrable v volume t (t + h))
    (huv : ∀ r ∈ Ioc t (t + h), ∫ s in t..r, v s = u r - u t) :
    ‖u t - h⁻¹ • ∫ r in t..t + h, u r‖ ≤ ∫ r in t..t + h, ‖v r‖ := by
  have hle : t ≤ t + h := by linarith
  have hu : IntervalIntegrable u volume t (t + h) := by
    refine ((intervalIntegral.continuousOn_primitive_interval' hv left_mem_uIcc).const_add
      (u t)).intervalIntegrable.congr fun r hr ↦ ?_
    rw [uIoc_of_le hle] at hr
    simp only [huv r hr, add_sub_cancel]
  have hbound (r : ℝ) (hr : r ∈ Ioc t (t + h)) : ‖u r - u t‖ ≤ ∫ s in t..t + h, ‖v s‖ := by
    rw [← huv r hr, intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
    exact TauCeti.intervalIntegral.norm_integral_le_setIntegral_norm
      (hv.1.mono_set Ioo_subset_Ioc_self) (left_mem_Icc.2 hle) (Ioc_subset_Icc_self hr)
  simpa only [add_sub_cancel_left] using
    TauCeti.intervalIntegral.norm_sub_inv_smul_integral_le (by linarith) hu hbound

/-- Integrating the integrals of `f` over the sliding windows `Ioc t (t + h)` that lie in
`Ioc a b`, that is over the starting points `t ∈ Ioc a (b - h)`, gives at most `ENNReal.ofReal h`
times the integral of `f` over `Ioc a b`. -/
theorem setLIntegral_setLIntegral_Ioc_add_le {f : ℝ → ℝ≥0∞} {a b : ℝ}
    (hf : AEMeasurable f (volume.restrict (Ioc a b))) (h : ℝ) :
    ∫⁻ t in Ioc a (b - h), ∫⁻ r in Ioc t (t + h), f r ≤
      ENNReal.ofReal h * ∫⁻ r in Ioc a b, f r := by
  -- Inside `Ioc a b`, `f` agrees with its extension by zero, to which the global identity applies.
  calc ∫⁻ t in Ioc a (b - h), ∫⁻ r in Ioc t (t + h), f r
      = ∫⁻ t in Ioc a (b - h), ∫⁻ r in Ioc t (t + h), (Ioc a b).indicator f r :=
        setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ setLIntegral_congr_fun
          measurableSet_Ioc fun r hr ↦ (indicator_of_mem (by grind) f).symm
    _ ≤ ∫⁻ t, ∫⁻ r in Ioc t (t + h), (Ioc a b).indicator f r := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal h * ∫⁻ r in Ioc a b, f r := by
      rw [lintegral_setLIntegral_Ioc_add ((aemeasurable_indicator_iff measurableSet_Ioc).2 hf),
        lintegral_indicator measurableSet_Ioc]

/-- If `f (s + (b - a)) ≤ f s` for every `s ∈ [a, a + t]`, that is, if `f` does not increase over
the length of the window `[a, b]`, then moving the window to the right by `t ≥ 0` does not increase
the integral of `f` over it. -/
theorem intervalIntegral_add_right_le_of_forall_le {f : ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (ht : 0 ≤ t) (hf : IntervalIntegrable f volume a (b + t))
    (h : ∀ s ∈ Icc a (a + t), f (s + (b - a)) ≤ f s) :
    ∫ s in (a + t)..(b + t), f s ≤ ∫ s in a..b, f s := by
  have hsub {c d : ℝ} (hc : c ∈ Icc a (b + t)) (hd : d ∈ Icc a (b + t)) :
      IntervalIntegrable f volume c d :=
    hf.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hc) (Icc_subset_uIcc hd))
  have ha : a ∈ Icc a (b + t) := by constructor <;> linarith
  have hb : b ∈ Icc a (b + t) := by constructor <;> linarith
  have hat : a + t ∈ Icc a (b + t) := by constructor <;> linarith
  have hbt : b + t ∈ Icc a (b + t) := by constructor <;> linarith
  -- The part `[b, b + t]` that enters is the translate by `b - a` of the part `[a, a + t]` that
  -- leaves.
  have hle : ∫ s in b..(b + t), f s ≤ ∫ s in a..(a + t), f s := by
    have hshift := intervalIntegral.integral_comp_add_right (a := a) (b := a + t) f (b - a)
    have hi := (hsub hb hbt).comp_add_right (b - a)
    rw [show a + (b - a) = b by ring, show a + t + (b - a) = b + t by ring] at hshift
    rw [sub_sub_cancel, show b + t - (b - a) = a + t by ring] at hi
    rw [← hshift]
    exact intervalIntegral.integral_mono_on (by linarith) hi (hsub ha hat) h
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (hsub ha hat) (hsub hat hbt)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (hsub ha hb) (hsub hb hbt)
  linarith

end TauCeti
