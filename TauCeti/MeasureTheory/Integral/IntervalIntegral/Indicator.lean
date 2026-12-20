/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Interval integrals of indicator functions

For a locally finite measure `μ` on `ℝ` and a null-measurable set `s`, the indicator of a
constant on `s` is interval integrable (`TauCeti.intervalIntegrable_indicator_const`, with the
case `1_s` as `TauCeti.intervalIntegrable_indicator_one`), and for `a ≤ b` the integral of `1_s`
over `a..b` is the measure of `s ∩ (a, b]` (`TauCeti.intervalIntegral.integral_indicator_one`).
For Lebesgue measure, the integral of a constant restricted to `(-∞, c)` is the difference
of the endpoints clipped at `c`, acting on that constant by scalar multiplication.
Restricting the integrand to `Ici p` raises the lower limit to `max a p` when both lower bounds
are at most the upper limit and the cutoff is at or below the lower limit or has measure zero.
For Lebesgue measure and `a ≤ n`, `TauCeti.intervalIntegral.integral_indicator_Ici_of_le`
evaluates `∫ t in a..x, (Ici n).indicator f t` as `∫ t in n..x, f t` or `0`, and
`TauCeti.intervalIntegral.integral_indicator_Ici_sub_pow_div_factorial_of_le` and
`TauCeti.intervalIntegral.integral_indicator_Ici_const_sub_pow_div_factorial_of_le` use it with
`TauCeti.intervalIntegral.integral_pow_div_factorial`, which integrates `t^j / j!` from `0`, to
integrate factorial-normalized powers `(t - n)^j / j!` and `(x - t)^j / j!` on a half-line.
Restricting an interval integrable function to a measurable set keeps it interval integrable
(`TauCeti.intervalIntegrable_indicator`).
The identity `indicator_eq_sub_setIntegral_indicator_of_hasDerivAt_off_countable` expresses an
interval-localized Banach-valued function using its right endpoint value and shorter-interval
indicators of its derivative, allowing countably many exceptional points. This uses Mathlib
FTC in the form `MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le`.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {μ : Measure ℝ} {s : Set ℝ}

/-- The indicator of a constant on a null-measurable set is interval integrable for a locally
finite measure. -/
theorem intervalIntegrable_indicator_const {E : Type*} [NormedAddCommGroup E]
    [IsLocallyFiniteMeasure μ] (hs : NullMeasurableSet s μ) (z : E) (a b : ℝ) :
    IntervalIntegrable (s.indicator fun _ ↦ z) μ a b :=
  (intervalIntegrable_const (c := z)).mono_fun
    (aestronglyMeasurable_const.indicator₀ (hs.mono Measure.restrict_le_self))
    (Filter.Eventually.of_forall fun y => by by_cases hy : y ∈ s <;> simp [hy])

/-- Restricting an interval integrable function to a measurable set keeps it interval
integrable. -/
theorem intervalIntegrable_indicator {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f μ a b) (hs : MeasurableSet s) :
    IntervalIntegrable (s.indicator f) μ a b :=
  intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp hf).indicator hs)

/-- The indicator of a null-measurable set is interval integrable for a locally finite
measure. -/
theorem intervalIntegrable_indicator_one [IsLocallyFiniteMeasure μ] (hs : NullMeasurableSet s μ)
    (a b : ℝ) : IntervalIntegrable (s.indicator (1 : ℝ → ℝ)) μ a b :=
  intervalIntegrable_indicator_const hs 1 a b

namespace intervalIntegral

/-- For `a ≤ b`, the integral of the indicator `1_s` of a null-measurable set over `a..b` is the
measure of `s ∩ (a, b]`. -/
theorem integral_indicator_one (hs : NullMeasurableSet s μ) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, s.indicator (1 : ℝ → ℝ) t ∂μ = μ.real (s ∩ Ioc a b) := by
  have h : NullMeasurableSet s (μ.restrict (Ioc a b)) := hs.mono Measure.restrict_le_self
  simp [_root_.intervalIntegral.integral_of_le hab, integral_indicator₀ h,
    measureReal_restrict_apply₀ h]

/-- An indicator of `Ici p` raises the lower limit of an interval integral to `max a p`
when `a` and `p` are both at most `b` and either `p ≤ a` or `μ {p} = 0`. -/
theorem integral_indicator_Ici_eq_integral_max {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a b p : ℝ}
    (hab : a ≤ b) (hpb : p ≤ b) (hp : p ≤ a ∨ μ {p} = 0) :
    (∫ t in a..b, (Ici p).indicator f t ∂μ) = ∫ t in max a p..b, f t ∂μ := by
  rw [_root_.intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Ici,
    _root_.intervalIntegral.integral_of_le (max_le hab hpb)]
  rcases hp with hpa | hp
  · have hset : Ioc a b ⊆ Ici p := fun _ ht ↦ hpa.trans ht.1.le
    rw [inter_eq_left.mpr hset, max_eq_left hpa]
  · have hset : Ioc a b ∩ Ici p =ᵐ[μ] Ioc a b ∩ Ioi p :=
      Filter.EventuallyEqSet.rfl.inter (Ioi_ae_eq_Ici' hp).symm
    rw [setIntegral_congr_set hset, Ioc_inter_Ioi]

/-- For `a ≤ n`, integrating `(Ici n).indicator f` from `a` to `x` gives `∫ t in n..x, f t`
when `n ≤ x` and `0` when `x < n`. -/
theorem integral_indicator_Ici_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a n : ℝ} (han : a ≤ n) (x : ℝ) :
    (∫ t in a..x, (Ici n).indicator f t) = (Ici n).indicator (fun y ↦ ∫ t in n..y, f t) x := by
  by_cases hx : n ≤ x
  · rw [indicator_of_mem hx, integral_indicator_Ici_eq_integral_max (han.trans hx) hx
      (.inr (measure_singleton _)), max_eq_right han]
  · -- Every point strictly between `a` and `x` lies below the cutoff `n`.
    rw [indicator_of_notMem hx, ← _root_.intervalIntegral.integral_zero]
    refine _root_.intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
    exact indicator_of_notMem (not_le_of_gt (ht.2.trans_le (max_le han (le_of_not_ge hx)))) _

/-- The factorial-normalized monomial `t^j / j!` integrates from `0` to `z` to
`z^(j + 1) / (j + 1)!`. -/
theorem integral_pow_div_factorial (j : ℕ) (z : ℝ) :
    (∫ t in (0 : ℝ)..z, t ^ j / (j.factorial : ℝ)) = z ^ (j + 1) / ((j + 1).factorial : ℝ) := by
  rw [_root_.intervalIntegral.integral_div, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero j), sub_zero, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, div_div, mul_comm ((j : ℝ) + 1)]

/-- Integrating the truncated monomial `(t - n)^j / j!` from `a ≤ n` raises its order
by one, with the same cutoff `n`. -/
theorem integral_indicator_Ici_sub_pow_div_factorial_of_le
    {a n : ℝ} (han : a ≤ n) (j : ℕ) (x : ℝ) :
    (∫ t in a..x, (Ici n).indicator (fun t ↦ (t - n) ^ j / (j.factorial : ℝ)) t) =
    (Ici n).indicator (fun t ↦ (t - n) ^ (j + 1) / ((j + 1).factorial : ℝ)) x := by
  rw [integral_indicator_Ici_of_le han]
  refine congrArg ((Ici n).indicator · x) (funext fun y ↦ ?_)
  -- Shift `t ↦ t - n` so the integral runs from `0` to `y - n`.
  rw [_root_.intervalIntegral.integral_comp_sub_right
    (fun t : ℝ ↦ t ^ j / (j.factorial : ℝ)), sub_self, integral_pow_div_factorial]

/-- Integrating the truncated reversed monomial `(x - t)^j / j!` from `a ≤ n` to `x` gives
`(x - n)^(j + 1) / (j + 1)!` when `n ≤ x` and `0` otherwise. -/
theorem integral_indicator_Ici_const_sub_pow_div_factorial_of_le
    {a n : ℝ} (han : a ≤ n) (j : ℕ) (x : ℝ) :
    (∫ t in a..x, (Ici n).indicator (fun t ↦ (x - t) ^ j / (j.factorial : ℝ)) t) =
    (Ici n).indicator (fun t ↦ (t - n) ^ (j + 1) / ((j + 1).factorial : ℝ)) x := by
  rw [integral_indicator_Ici_of_le han, indicator_apply, indicator_apply]
  refine if_ctx_congr Iff.rfl (fun _ ↦ ?_) fun _ ↦ rfl
  -- Reflect `t ↦ x - t` so the integral runs from `0` to `x - n`.
  rw [_root_.intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ t ^ j / (j.factorial : ℝ)) x, sub_self, integral_pow_div_factorial]

open _root_.intervalIntegral in
/-- The interval integral of a constant on `(-∞, c)` is the oriented difference of the
endpoints clipped at `c`, times that constant. -/
theorem integral_indicator_Iio_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a b c : ℝ) (z : E) :
    (∫ t in a..b, (Iio c).indicator (fun _ ↦ z) t) = (min b c - min a c) • z := by
  have hint (x y : ℝ) : IntervalIntegrable ((Iio c).indicator (fun _ ↦ z)) volume x y :=
    intervalIntegrable_indicator_const measurableSet_Iio.nullMeasurableSet z x y
  have h (x : ℝ) : (∫ t in c..x, (Iio c).indicator (fun _ ↦ z) t) = (min x c - c) • z := by
    rcases le_total x c with hxc | hcx
    · rw [integral_symm, integral_congr_Ioo_of_le hxc (g := fun _ ↦ z)
          (fun t ht ↦ indicator_of_mem ht.2 _), _root_.intervalIntegral.integral_const,
        min_eq_left hxc, ← neg_smul, neg_sub]
    · rw [integral_congr_Ioo_of_le hcx (g := fun _ ↦ 0)
          (fun t ht ↦ indicator_of_notMem (not_lt_of_ge ht.1.le) _), min_eq_right hcx]
      simp
  rw [← integral_interval_sub_left (hint c b) (hint c a), h, h, ← sub_smul,
    sub_sub_sub_cancel_right]

end intervalIntegral

/-- A function localized to an open interval is its right endpoint value on that interval
minus the integral of its derivative localized to shorter intervals. This formula includes
both endpoints, where all terms vanish, and allows a prescribed derivative away from a
countable set. Continuity is still required at the exceptional points. -/
theorem indicator_eq_sub_setIntegral_indicator_of_hasDerivAt_off_countable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f d : ℝ → E} {a b : ℝ} {s : Set ℝ} (hs : s.Countable)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b \ s, HasDerivAt f (d t) t)
    (hi : IntervalIntegrable d volume a b) (ξ : ℝ) :
    (Ioo a b).indicator f ξ = (Ioo a b).indicator (fun _ ↦ f b) ξ -
      ∫ t in Icc a b, (Ioo a t).indicator (fun _ ↦ d t) ξ := by
  by_cases hξ : a < ξ ∧ ξ < b
  · have heq : (fun t ↦ (Ioo a t).indicator (fun _ ↦ d t) ξ) = (Ioi ξ).indicator d := by
      ext t
      simp [indicator, hξ.1]
    have hinter : Icc a b ∩ Ioi ξ = Ioc ξ b := by
      ext t
      simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
      grind
    rw [indicator_of_mem hξ, indicator_of_mem hξ, heq,
      setIntegral_indicator measurableSet_Ioi, hinter,
      ← _root_.intervalIntegral.integral_of_le hξ.2.le]
    have hsub : Icc ξ b ⊆ Icc a b := Icc_subset_Icc hξ.1.le le_rfl
    rw [integral_eq_of_hasDerivAt_off_countable_of_le f d hξ.2.le hs
      (hf.mono hsub) (fun t ht ↦ hd t ⟨⟨hξ.1.trans ht.1.1, ht.1.2⟩, ht.2⟩)
      (hi.mono_set (by
        rw [uIcc_of_le hξ.2.le, uIcc_of_le (hξ.1.trans hξ.2).le]
        exact hsub)), sub_sub_cancel]
  · rw [indicator_of_notMem hξ, indicator_of_notMem hξ, zero_sub,
      eq_neg_iff_add_eq_zero, zero_add]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    exact indicator_of_notMem (by simp only [mem_Ioo] at *; grind) _

end TauCeti
