/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import TauCeti.Analysis.SpecialFunctions.Integrals.Monomial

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
For `a ≤ n` and `μ {n} = 0`,
`TauCeti.intervalIntegral.integral_indicator_Ici_of_le` evaluates
`∫ t in a..x, (Ici n).indicator f t ∂μ` as `∫ t in n..x, f t ∂μ` or `0`. For Lebesgue measure,
`TauCeti.intervalIntegral.integral_indicator_Ici_sub_pow_div_factorial_of_le` and
`TauCeti.intervalIntegral.integral_indicator_Ici_const_sub_pow_div_factorial_of_le` use it with
`TauCeti.intervalIntegral.integral_pow_div_factorial`, which integrates `t^j / j!` from `0`, to
integrate factorial-normalized powers `(t - n)^j / j!` and `(x - t)^j / j!` on a half-line.
Restricting an interval integrable function to a null-measurable set preserves interval
integrability (`IntervalIntegrable.indicator`).
The identity `indicator_eq_sub_setIntegral_indicator_of_hasDerivAt_off_countable` expresses an
interval-localized Banach-valued function using its right endpoint value and shorter-interval
indicators of its derivative, allowing countably many exceptional points. This uses Mathlib
FTC in the form `MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le`.
For a measure with null singletons, the integral over `[a, b]` of the indicator of `Iic c` is the
interval integral from `a` to `c` clamped to `[a, b]`
(`TauCeti.intervalIntegral.setIntegral_Icc_indicator_Iic`).
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {μ : Measure ℝ} {s : Set ℝ}

/-- Restricting an interval integrable function to a null-measurable set preserves
interval integrability. -/
theorem _root_.IntervalIntegrable.indicator {E : Type*} [TopologicalSpace E] [ENormedAddMonoid E]
    {f : ℝ → E} {a b : ℝ} (hf : IntervalIntegrable f μ a b) (hs : NullMeasurableSet s μ) :
    IntervalIntegrable (s.indicator f) μ a b :=
  ⟨Integrable.indicator₀ hf.1 (hs.mono Measure.restrict_le_self),
    Integrable.indicator₀ hf.2 (hs.mono Measure.restrict_le_self)⟩

/-- The indicator of a constant on a null-measurable set is interval integrable for a locally
finite measure. -/
theorem intervalIntegrable_indicator_const {E : Type*} [NormedAddCommGroup E]
    [IsLocallyFiniteMeasure μ] (hs : NullMeasurableSet s μ) (z : E) (a b : ℝ) :
    IntervalIntegrable (s.indicator fun _ ↦ z) μ a b :=
  (intervalIntegrable_const (c := z)).indicator hs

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

/-- For `a ≤ n` and `μ {n} = 0`, integrating `(Ici n).indicator f`
from `a` to `x` gives `∫ t in n..x, f t ∂μ` when `n ≤ x` and `0` when `x < n`. -/
theorem integral_indicator_Ici_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a n : ℝ} (han : a ≤ n) (hn : μ {n} = 0) (x : ℝ) :
    (∫ t in a..x, (Ici n).indicator f t ∂μ) =
      (Ici n).indicator (fun y ↦ ∫ t in n..y, f t ∂μ) x := by
  by_cases hx : n ≤ x
  · rw [indicator_of_mem hx, integral_indicator_Ici_eq_integral_max (han.trans hx) hx
      (.inr hn), max_eq_right han]
  · -- The reversed interval may include the cutoff itself when `a = n`.
    rw [indicator_of_notMem hx]
    refine _root_.intervalIntegral.integral_zero_ae ?_
    have hne : ∀ᵐ t ∂μ, t ≠ n := measure_eq_zero_iff_ae_notMem.mp hn
    filter_upwards [hne] with t htn ht
    have hlt : t < n := lt_of_le_of_ne (ht.2.trans (max_le han (le_of_not_ge hx))) htn
    exact indicator_of_notMem (not_le_of_gt hlt) _

/-- Integrating the truncated monomial `(t - n)^j / j!` from `a ≤ n` raises its order
by one, with the same cutoff `n`. -/
theorem integral_indicator_Ici_sub_pow_div_factorial_of_le
    {a n : ℝ} (han : a ≤ n) (j : ℕ) (x : ℝ) :
    (∫ t in a..x, (Ici n).indicator (fun t ↦ (t - n) ^ j / (j.factorial : ℝ)) t) =
    (Ici n).indicator (fun t ↦ (t - n) ^ (j + 1) / ((j + 1).factorial : ℝ)) x := by
  rw [integral_indicator_Ici_of_le (μ := volume) han (measure_singleton _)]
  refine indicator_eq_indicator Iff.rfl ?_
  -- Shift `t ↦ t - n` so the integral runs from `0` to `x - n`.
  rw [_root_.intervalIntegral.integral_comp_sub_right
    (fun t : ℝ ↦ t ^ j / (j.factorial : ℝ)), sub_self, integral_pow_div_factorial]

/-- Integrating the truncated reversed monomial `(x - t)^j / j!` from `a ≤ n` to `x` gives
`(x - n)^(j + 1) / (j + 1)!` when `n ≤ x` and `0` otherwise. -/
theorem integral_indicator_Ici_const_sub_pow_div_factorial_of_le
    {a n : ℝ} (han : a ≤ n) (j : ℕ) (x : ℝ) :
    (∫ t in a..x, (Ici n).indicator (fun t ↦ (x - t) ^ j / (j.factorial : ℝ)) t) =
    (Ici n).indicator (fun t ↦ (t - n) ^ (j + 1) / ((j + 1).factorial : ℝ)) x := by
  rw [integral_indicator_Ici_of_le (μ := volume) han (measure_singleton _)]
  refine indicator_eq_indicator Iff.rfl ?_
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

/-- Integrating the indicator of `Iic c` over `[a, b]`, for a measure with null singletons, is
integrating over `a..max a (min c b)`, the interval from `a` to `c` clamped to `[a, b]`. -/
theorem setIntegral_Icc_indicator_Iic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NullSingletonClass μ] (G : ℝ → E) (a b c : ℝ) :
    ∫ x in Icc a b, (Iic c).indicator G x ∂μ = ∫ x in a..max a (min c b), G x ∂μ := by
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  by_cases h : a ≤ min c b
  · have hset : Iic c ∩ Icc a b = Icc a (min c b) := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
      tauto
    rw [hset, max_eq_right h, _root_.intervalIntegral.integral_of_le h,
      integral_Icc_eq_integral_Ioc]
  · have hempty : Iic c ∩ Icc a b = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      h (le_min (hx.2.1.trans hx.1) (hx.2.1.trans hx.2.2))
    rw [hempty, max_eq_left (le_of_not_ge h)]
    simp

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
