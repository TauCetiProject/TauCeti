/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Additional lemmas for the lower Lebesgue integral

This file records null-measurable monotonicity and constant lower bounds for set Lebesgue integrals,
extending Mathlib's `MeasureTheory.setLIntegral_mono_ae'` and `MeasureTheory.setLIntegral_mono'`
from `MeasurableSet` to `NullMeasurableSet` (parallel to `MeasureTheory.setLIntegral_congr_fun_ae₀`
and `MeasureTheory.setLIntegral_congr_fun₀`). It also records the matching upper bound: if
`μ t ≤ m` and `f x · m ≤ w` on `t`, then `∫_t f dμ ≤ w`, with no measurability assumptions.
A decreasing density ratio gives a decreasing ratio of lower integrals on initial intervals.

## Main statements

* `TauCeti.exists_measurableSet_le_of_lintegral_ne_zero` gives a positive constant lower bound
  on a measurable set of positive measure whenever the lower integral is nonzero.
* `TauCeti.antitoneOn_setLIntegral_Ioo_div`: monotonicity of the ratio of initial-interval
  lower integrals under a decreasing density ratio.
* `TauCeti.setLIntegral_mono_ae'₀`: monotonicity of the set Lebesgue integral over a
  null-measurable set from an almost-everywhere bound on the set.
* `TauCeti.setLIntegral_mono'₀`: monotonicity of the set Lebesgue integral over a null-measurable
  set from a pointwise bound on the set.
* `TauCeti.mul_measure_le_setLIntegral_ae₀`: if `c ≤ f x` for `μ`-almost every `x ∈ s` and `s` is
  null-measurable, then `c * μ s ≤ ∫⁻ x in s, f x ∂μ`.
* `TauCeti.mul_measure_le_setLIntegral₀`: pointwise form of
  `TauCeti.mul_measure_le_setLIntegral_ae₀`.
* `TauCeti.setLIntegral_le_of_measure_le_of_forall_mul_le`: if `μ t ≤ m` and `f x * m ≤ w` for
  every `x ∈ t`, then `∫⁻ x in t, f x ∂μ ≤ w`.
* `TauCeti.eq_of_forall_mul_eq_mul_of_lintegral_eq`: two proportional `ℝ≥0`-valued functions
  with the same nonzero finite Lebesgue integral are equal.
* `MeasureTheory.lintegral_le_lintegral_of_forall_measure_le`: if `μ s ≤ ν s` for every set `s` of
  a sub-σ-algebra `m`, then `∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν` for every `m`-measurable `f : α → ℝ≥0∞`.
* `MeasureTheory.exists_measurable_le_lintegral_rpow_eq`: every `f : α → ℝ≥0∞` has a measurable
  minorant `g ≤ f` with `∫⁻ g ^ p = ∫⁻ f ^ p`, for `p ≥ 0`.
* `TauCeti.lintegral_div_const_rpow`: dividing by a constant `t ≠ 0` scales the integral of a
  `p`-th power, `p ≥ 0`, by `t⁻ᵖ`: `∫⁻ (h / t) ^ p ∂μ = (t ^ p)⁻¹ ∫⁻ h ^ p ∂μ`.
* `TauCeti.measure_ne_top_of_setLIntegral_ne_top`: if `f` is bounded below by a nonzero constant
  outside a set of finite measure, then finite lower integral on `s` forces `μ s ≠ ∞`.
* `MeasureTheory.ae_lt_top_of_ae_le`: a function with an almost everywhere measurable upper bound of
  finite integral is finite almost everywhere.
* `TauCeti.measure_singleton_eq_zero_of_setLIntegral_ne_top`: a finite lower integral on `s` gives
  no mass to a point of `s` where `f` is infinite.
* `TauCeti.setLIntegral_le_add_mul_measure_sdiff`: if `f ≤ c` almost everywhere on `s \ t`, then
  `∫⁻ x in s, f x ∂μ ≤ (∫⁻ x in t, f x ∂μ) + c * μ (s \ t)`.
* `TauCeti.setLIntegral_eq_setLIntegral_inter`: if `f` vanishes almost everywhere on `s \ t`, then
  `∫⁻ x in s, f x ∂μ = ∫⁻ x in s ∩ t, f x ∂μ`.
* `TauCeti.setLIntegral_le_of_measure_le` and `TauCeti.setLIntegral_eq_iff_of_measure_eq`: the
  bathtub inequality and its equality characterization for lower Lebesgue integrals.

## References

* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS, 2001, Theorem 1.14 (bathtub principle).
  See also the [errata for p. 28](https://loss.math.gatech.edu/other/2ndedition/errata161118.pdf)
  on finiteness of the minimum in the uniqueness statement.
-/

public section

namespace TauCeti

open Filter MeasureTheory Set
open scoped ENNReal NNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Monotonicity of the set Lebesgue integral over a null-measurable set, under an
almost-everywhere bound on the set. This extends Mathlib's `MeasureTheory.setLIntegral_mono_ae'`
from `MeasurableSet` to `NullMeasurableSet`. -/
theorem setLIntegral_mono_ae'₀ {s : Set α} {f g : α → ℝ≥0∞} (hs : NullMeasurableSet s μ)
    (hfg : ∀ᵐ x ∂μ, x ∈ s → f x ≤ g x) : ∫⁻ x in s, f x ∂μ ≤ ∫⁻ x in s, g x ∂μ :=
  lintegral_mono_ae <| (ae_restrict_iff'₀ hs).2 hfg

/-- Monotonicity of the set Lebesgue integral over a null-measurable set, under a pointwise bound
on the set. This extends Mathlib's `MeasureTheory.setLIntegral_mono'` from `MeasurableSet` to
`NullMeasurableSet`. -/
theorem setLIntegral_mono'₀ {s : Set α} {f g : α → ℝ≥0∞} (hs : NullMeasurableSet s μ)
    (hfg : ∀ x ∈ s, f x ≤ g x) : ∫⁻ x in s, f x ∂μ ≤ ∫⁻ x in s, g x ∂μ :=
  setLIntegral_mono_ae'₀ hs (ae_of_all _ hfg)

/-- If `c ≤ f x` for `μ`-almost every `x ∈ s` and `s` is null-measurable, then
`c * μ s ≤ ∫⁻ x in s, f x ∂μ`. -/
theorem mul_measure_le_setLIntegral_ae₀ {s : Set α} {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (hs : NullMeasurableSet s μ) (hcf : ∀ᵐ x ∂μ, x ∈ s → c ≤ f x) :
    c * μ s ≤ ∫⁻ x in s, f x ∂μ := by
  rw [← setLIntegral_const]
  exact setLIntegral_mono_ae'₀ hs hcf

/-- If `c ≤ f x` for every `x ∈ s` and `s` is null-measurable, then
`c * μ s ≤ ∫⁻ x in s, f x ∂μ`. -/
theorem mul_measure_le_setLIntegral₀ {s : Set α} {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (hs : NullMeasurableSet s μ) (hcf : ∀ x ∈ s, c ≤ f x) :
    c * μ s ≤ ∫⁻ x in s, f x ∂μ :=
  mul_measure_le_setLIntegral_ae₀ hs (ae_of_all _ hcf)

/-- If `μ t ≤ m` and `f x · m ≤ w` on `t`, then the integral of `f` over `t` is at most `w`.
Neither `f` nor `t` needs to be measurable. -/
theorem setLIntegral_le_of_measure_le_of_forall_mul_le {f : α → ℝ≥0∞} {t : Set α} {m w : ℝ≥0∞}
    (hm : μ t ≤ m) (h : ∀ x ∈ t, f x * m ≤ w) : ∫⁻ x in t, f x ∂μ ≤ w := by
  rcases eq_or_ne m 0 with h0 | h0
  · rw [setLIntegral_measure_zero _ _ (nonpos_iff_eq_zero.1 (h0 ▸ hm))]
    exact zero_le
  rcases eq_or_ne w ∞ with htop | htop
  · exact htop ▸ le_top
  calc ∫⁻ x in t, f x ∂μ
    _ ≤ ∫⁻ _ in t, w / m ∂μ := setLIntegral_mono measurable_const fun x hx ↦
        (ENNReal.le_div_iff_mul_le (.inl h0) (.inr htop)).2 (h x hx)
    _ = w / m * μ t := setLIntegral_const t _
    _ ≤ m * (w / m) := by rw [mul_comm]; gcongr
    _ ≤ w := ENNReal.mul_div_le

/-- Two functions `f g : α → ℝ≥0` with `g x * f y = f x * g y` for every `x`, where `f y ≠ 0`
(so `g` is a constant multiple of `f`), and with the same nonzero finite Lebesgue integral, are
equal. -/
theorem eq_of_forall_mul_eq_mul_of_lintegral_eq {f g : α → ℝ≥0} {y : α}
    (hy : f y ≠ 0) (hprop : ∀ x, g x * f y = f x * g y)
    (hmass : ∫⁻ x, (f x : ℝ≥0∞) ∂μ = ∫⁻ x, (g x : ℝ≥0∞) ∂μ)
    (hmass₀ : ∫⁻ x, (f x : ℝ≥0∞) ∂μ ≠ 0) (hmass₁ : ∫⁻ x, (f x : ℝ≥0∞) ∂μ ≠ ∞) : f = g := by
  set c : ℝ≥0 := g y / f y
  have hc (x : α) : g x = c * f x := by
    rw [div_mul_eq_mul_div, eq_div_iff hy, hprop, mul_comm]
  have hint : ∫⁻ x, (g x : ℝ≥0∞) ∂μ = c * ∫⁻ x, (f x : ℝ≥0∞) ∂μ := by
    simp only [hc, ENNReal.coe_mul]
    exact lintegral_const_mul' _ _ ENNReal.coe_ne_top
  have hc1 : (c : ℝ≥0∞) = 1 := by
    refine (ENNReal.mul_left_inj hmass₀ hmass₁).mp ?_
    rw [one_mul, ← hint, ← hmass]
  funext x
  rw [hc x, ENNReal.coe_eq_one.mp hc1, one_mul]

/-- If `μ s ≤ ν s` for every set `s` of a sub-σ-algebra `m`, then the integral against `μ` of an
`m`-measurable function with values in `[0, ∞]` is at most its integral against `ν`. -/
theorem _root_.MeasureTheory.lintegral_le_lintegral_of_forall_measure_le {α : Type*}
    {m m0 : MeasurableSpace α} (hm : m ≤ m0) {μ ν : Measure α}
    (hμν : ∀ s, MeasurableSet[m] s → μ s ≤ ν s) {f : α → ℝ≥0∞} (hf : Measurable[m] f) :
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν := by
  rw [← lintegral_trim hm hf, ← lintegral_trim hm hf]
  refine lintegral_mono' (Measure.le_iff.2 fun s hs ↦ ?_) le_rfl
  rw [trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs]
  exact hμν s hs

/-- Dividing by a constant: `∫⁻ (h / t) ^ p ∂μ = (t ^ p)⁻¹ ∫⁻ h ^ p ∂μ` for `t ≠ 0` and `p ≥ 0`. -/
theorem lintegral_div_const_rpow (h : α → ℝ≥0∞) {t : ℝ≥0∞} (ht : t ≠ 0) {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ x, (h x / t) ^ p ∂μ = (t ^ p)⁻¹ * ∫⁻ x, h x ^ p ∂μ := by
  simp_rw [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hp, ENNReal.inv_rpow]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (by positivity)), mul_comm]

/-- Every function `f : α → ℝ≥0∞` has a measurable minorant `g ≤ f` with the same integral
`∫⁻ g ^ p = ∫⁻ f ^ p`, for every exponent `p ≥ 0`. -/
theorem _root_.MeasureTheory.exists_measurable_le_lintegral_rpow_eq (f : α → ℝ≥0∞) {p : ℝ}
    (hp : 0 ≤ p) :
    ∃ g : α → ℝ≥0∞, Measurable g ∧ g ≤ f ∧ ∫⁻ a, f a ^ p ∂μ = ∫⁻ a, g a ^ p ∂μ := by
  rcases hp.eq_or_lt with rfl | hp
  · exact ⟨0, measurable_zero, zero_le, by simp only [ENNReal.rpow_zero]⟩
  obtain ⟨u, hu, hu_le, hu_eq⟩ := exists_measurable_le_lintegral_eq μ fun a ↦ f a ^ p
  refine ⟨fun a ↦ u a ^ (1 / p), hu.pow_const _, fun a ↦ ?_, ?_⟩
  · calc u a ^ (1 / p) ≤ (f a ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow (hu_le a) (by positivity)
      _ = f a := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
  · simp_rw [hu_eq, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

-- Restrict to `s` first so only the complement of the measurable hull needs to be measurable.
private theorem mul_measure_sdiff_toMeasurable_le_setLIntegral {s t : Set α} {f : α → ℝ≥0∞}
    {c : ℝ≥0∞} (hcf : ∀ᵐ x ∂μ, x ∉ t → c ≤ f x) :
    c * μ (s \ toMeasurable μ t) ≤ ∫⁻ x in s \ toMeasurable μ t, f x ∂μ := by
  have hm := (measurableSet_toMeasurable μ t).compl
  rw [sdiff_eq, inter_comm, ← Measure.restrict_apply hm, ← Measure.restrict_restrict hm]
  exact mul_measure_le_setLIntegral_ae₀ hm.nullMeasurableSet <|
    (ae_restrict_of_ae hcf).mono fun _ h hx ↦ h fun ht ↦ hx (subset_toMeasurable μ t ht)

/-- If `f` is bounded below by a nonzero constant `c` almost everywhere outside a set `t` of finite
measure, then any set `s` on which `f` has finite lower integral has finite measure. Neither `f`,
`s`, nor `t` needs to be measurable. -/
theorem measure_ne_top_of_setLIntegral_ne_top {s t : Set α} {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (ht : μ t ≠ ∞) (hc : c ≠ 0) (hcf : ∀ᵐ x ∂μ, x ∉ t → c ≤ f x)
    (hf : (∫⁻ x in s, f x ∂μ) ≠ ∞) : μ s ≠ ∞ := by
  have htail : c * μ (s \ toMeasurable μ t) ≠ ∞ :=
    ne_top_of_le_ne_top hf <| (mul_measure_sdiff_toMeasurable_le_setLIntegral hcf).trans
      (lintegral_mono_set sdiff_subset)
  rw [← measure_inter_add_sdiff s (measurableSet_toMeasurable μ t)]
  exact ENNReal.add_ne_top.mpr
    ⟨ne_top_of_le_ne_top (by rwa [measure_toMeasurable]) (measure_mono inter_subset_right),
      (ENNReal.lt_top_of_mul_ne_top_right htail hc).ne⟩

/-- A finite lower integral charges no point where the integrand is infinite: if `x ∈ s`,
`f x = ∞` and `∫⁻ y in s, f y ∂μ ≠ ∞`, then `μ {x} = 0`. Neither `f` nor `s` needs to be
measurable. -/
theorem measure_singleton_eq_zero_of_setLIntegral_ne_top [MeasurableSingletonClass α] {s : Set α}
    {f : α → ℝ≥0∞} {x : α} (hx : x ∈ s) (hfx : f x = ∞) (hf : ∫⁻ y in s, f y ∂μ ≠ ∞) :
    μ {x} = 0 := by
  by_contra hμx
  refine hf (eq_top_iff.2 ?_)
  calc ∞ = f x * μ {x} := by rw [hfx, ENNReal.top_mul hμx]
    _ = ∫⁻ y in {x}, f y ∂μ := (lintegral_singleton _ _).symm
    _ ≤ ∫⁻ y in s, f y ∂μ := lintegral_mono_set (singleton_subset_iff.2 hx)

/-- A function which is almost everywhere at most an almost everywhere measurable function of finite
integral is finite almost everywhere. The function itself need not be measurable, so finiteness of
its own lower integral would not be enough. -/
theorem _root_.MeasureTheory.ae_lt_top_of_ae_le {f g : α → ℝ≥0∞} (hg : AEMeasurable g μ)
    (hfg : f ≤ᵐ[μ] g) (hg_top : ∫⁻ x, g x ∂μ ≠ ∞) : ∀ᵐ x ∂μ, f x < ∞ := by
  filter_upwards [hfg, ae_lt_top' hg hg_top] with x hx hx' using hx.trans_lt hx'

/-- Bounding `∫⁻ x in s, f x ∂μ` by `∫⁻ x in t, f x ∂μ` plus an upper bound on `s \ t`: if `f ≤ c`
almost everywhere on `s \ t`, then `∫⁻ x in s, f x ∂μ ≤ (∫⁻ x in t, f x ∂μ) + c * μ (s \ t)`.
Neither `f`, `s`, nor `t` needs to be measurable. -/
theorem setLIntegral_le_add_mul_measure_sdiff {f : α → ℝ≥0∞} {s : Set α} (t : Set α)
    {c : ℝ≥0∞} (hfc : ∀ᵐ x ∂μ, x ∈ s \ t → f x ≤ c) :
    ∫⁻ x in s, f x ∂μ ≤ (∫⁻ x in t, f x ∂μ) + c * μ (s \ t) := by
  calc ∫⁻ x in s, f x ∂μ
      ≤ ∫⁻ x in t ∪ s \ t, f x ∂μ := lintegral_mono_set (by simp)
    _ ≤ (∫⁻ x in t, f x ∂μ) + ∫⁻ x in s \ t, f x ∂μ := lintegral_union_le _ _ _
    _ ≤ (∫⁻ x in t, f x ∂μ) + c * μ (s \ t) := by
        gcongr
        exact (setLIntegral_mono_ae aemeasurable_const hfc).trans_eq (setLIntegral_const _ _)

/-- A function that vanishes almost everywhere on `s \ t` has the same lower integral over `s` as
over `s ∩ t`. Neither `f`, `s`, nor `t` needs to be measurable. -/
theorem setLIntegral_eq_setLIntegral_inter {f : α → ℝ≥0∞} {s t : Set α}
    (hf : ∀ᵐ x ∂μ, x ∈ s \ t → f x = 0) : ∫⁻ x in s, f x ∂μ = ∫⁻ x in s ∩ t, f x ∂μ := by
  refine le_antisymm ?_ (lintegral_mono_set inter_subset_left)
  have hle : ∀ᵐ x ∂μ, x ∈ s \ (s ∩ t) → f x ≤ 0 := by
    filter_upwards [hf] with x hx hxs
    exact (hx (by rwa [sdiff_self_inter] at hxs)).le
  simpa using setLIntegral_le_add_mul_measure_sdiff (s ∩ t) hle

/-- **Bathtub inequality.** If `I` has finite measure `μ I ≤ μ s` and `f ≤ c` almost everywhere on
`I` while `c ≤ f` almost everywhere outside `I`, then `∫⁻ x in I, f x ∂μ ≤ ∫⁻ x in s, f x ∂μ`.
Neither `f`, `I`, nor `s` needs to be measurable, and `μ s` may be infinite.

This set version of the bathtub principle (Lieb and Loss, *Analysis*, Theorem 1.14) compares
the mass removed from `I` with the mass added outside it. The direct comparison avoids any
σ-finiteness assumption on `μ`. -/
theorem setLIntegral_le_of_measure_le {I s : Set α} (hfin : μ I ≠ ∞) (hmass : μ I ≤ μ s)
    {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (hle : ∀ᵐ x ∂μ, x ∈ I → f x ≤ c) (hge : ∀ᵐ x ∂μ, x ∉ I → c ≤ f x) :
    ∫⁻ x in I, f x ∂μ ≤ ∫⁻ x in s, f x ∂μ := by
  -- Take the hull of `s` for the finite measure restricted to `I`, even when `μ s = ∞`.
  -- The two intersections then carry the same measure, leaving only the differences to compare.
  let T := toMeasurable μ I
  let U := toMeasurable (μ.restrict I) s
  have hT : MeasurableSet T := measurableSet_toMeasurable μ I
  have hU : MeasurableSet U := measurableSet_toMeasurable _ _
  have hfin' : μ (s ∩ T) ≠ ∞ :=
    ne_top_of_le_ne_top (by rwa [measure_toMeasurable]) (measure_mono inter_subset_right)
  have hinter : μ.restrict (I ∩ U) = μ.restrict (s ∩ T) := by
    have h : μ.restrict I s ≠ ∞ := by
      rwa [← Measure.restrict_toMeasurable hfin, Measure.restrict_apply' hT]
    rw [inter_comm, ← Measure.restrict_restrict hU, Measure.restrict_toMeasurable h,
      ← Measure.restrict_toMeasurable hfin, Measure.restrict_restrict' hT]
  have hdiff : μ (I \ U) ≤ μ (s \ T) := by
    have heq : μ (I ∩ U) = μ (s ∩ T) := by
      rw [← Measure.restrict_apply_univ, hinter, Measure.restrict_apply_univ]
    rw [← ENNReal.add_le_add_iff_left hfin', measure_inter_add_sdiff s hT, ← heq,
      measure_inter_add_sdiff I hU]
    exact hmass
  have hupper : ∫⁻ x in I \ U, f x ∂μ ≤ c * μ (I \ U) :=
    (setLIntegral_mono_ae (s := I \ U) aemeasurable_const (hle.mono fun _ h hx ↦ h hx.1)).trans_eq
      (setLIntegral_const _ _)
  rw [← lintegral_inter_add_sdiff f I hU, ← lintegral_inter_add_sdiff f s hT, hinter]
  exact add_le_add le_rfl <| hupper.trans <| (mul_le_mul_right hdiff c).trans
    (mul_measure_sdiff_toMeasurable_le_setLIntegral hge)

/-- **Equality in the bathtub inequality.** If `I` and `s` are null-measurable sets of the same
finite measure, `∫⁻ x in I, f x ∂μ ≠ ∞`, `f < c` almost everywhere on `I`, and `c ≤ f` almost
everywhere outside `I`, then `∫⁻ x in I, f x ∂μ = ∫⁻ x in s, f x ∂μ` if and only if
`s =ᵐ[μ] I`. The function `f` need not be measurable and `c` may be `∞`.

As in the uniqueness clause of Lieb and Loss, *Analysis*, Theorem 1.14 (with errata), the
minimum must be finite. Otherwise every competitor of the same measure has infinite integral. -/
theorem setLIntegral_eq_iff_of_measure_eq {I s : Set α} (hI : NullMeasurableSet I μ)
    (hs : NullMeasurableSet s μ) (hfin : μ I ≠ ∞) (hmass : μ I = μ s)
    {f : α → ℝ≥0∞} {c : ℝ≥0∞} (hIfin : (∫⁻ x in I, f x ∂μ) ≠ ∞)
    (hlt : ∀ᵐ x ∂μ, x ∈ I → f x < c) (hge : ∀ᵐ x ∂μ, x ∉ I → c ≤ f x) :
    (∫⁻ x in I, f x ∂μ) = (∫⁻ x in s, f x ∂μ) ↔ s =ᵐ[μ] I := by
  refine ⟨fun heq ↦ ?_, fun h ↦ setLIntegral_congr h.symm⟩
  have hdiff : μ (I \ s) = μ (s \ I) :=
    measure_sdiff_symm hI hs hmass (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))
  have hsplitI : (∫⁻ x in I ∩ s, f x ∂μ) + ∫⁻ x in I \ s, f x ∂μ = ∫⁻ x in I, f x ∂μ := by
    rw [← lintegral_add_measure, Measure.restrict_inter_add_sdiff₀ I hs]
  have hsplits : (∫⁻ x in I ∩ s, f x ∂μ) + ∫⁻ x in s \ I, f x ∂μ = ∫⁻ x in s, f x ∂μ := by
    rw [inter_comm, ← lintegral_add_measure, Measure.restrict_inter_add_sdiff₀ s hI]
  have hinter_fin : (∫⁻ x in I ∩ s, f x ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top hIfin (lintegral_mono_set inter_subset_left)
  have hseq : (∫⁻ x in I \ s, f x ∂μ) = ∫⁻ x in s \ I, f x ∂μ :=
    (ENNReal.add_right_inj hinter_fin).mp (by rw [hsplitI, hsplits, heq])
  have hlower : ∫⁻ _ in I \ s, c ∂μ ≤ ∫⁻ x in s \ I, f x ∂μ := by
    rw [setLIntegral_const, hdiff]
    exact mul_measure_le_setLIntegral_ae₀ (hs.diff hI) (hge.mono fun _ h hx ↦ h hx.2)
  have hIs_zero : μ (I \ s) = 0 := by
    by_contra hne
    have hlt_int : ∫⁻ x in I \ s, f x ∂μ < ∫⁻ _ in I \ s, c ∂μ :=
      lintegral_strict_mono (by simp [Measure.restrict_eq_zero, hne]) aemeasurable_const
        (ne_top_of_le_ne_top hIfin (lintegral_mono_set sdiff_subset))
        ((ae_restrict_iff'₀ (hI.diff hs)).2 (hlt.mono fun _ h hx ↦ h hx.1))
    exact hlt_int.not_ge (hlower.trans_eq hseq.symm)
  exact ae_eq_set.mpr ⟨hdiff.symm.trans hIs_zero, hIs_zero⟩

/-- A decreasing density ratio gives a decreasing ratio of initial-interval integrals. -/
theorem antitoneOn_setLIntegral_Ioo_div {μ : Measure ℝ} {f g : ℝ → ℝ≥0∞} {a R : ℝ}
    (hg : Measurable g) (hg0 : ∀ x ∈ Ioo a R, g x ≠ 0) (hg_top : ∀ x ∈ Ioo a R, g x ≠ ⊤)
    (hm : AntitoneOn (fun x ↦ f x / g x) (Ioo a R))
    (hG0 : ∀ r ∈ Ioc a R, (∫⁻ x in Ioo a r, g x ∂μ) ≠ 0)
    (hG_top : ∀ r ∈ Ioc a R, (∫⁻ x in Ioo a r, g x ∂μ) ≠ ⊤) :
    AntitoneOn (fun r ↦ (∫⁻ x in Ioo a r, f x ∂μ) / (∫⁻ x in Ioo a r, g x ∂μ)) (Ioc a R) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  let c := f s / g s
  let q := (∫⁻ x in Ioo a s, f x ∂μ) / (∫⁻ x in Ioo a s, g x ∂μ)
  have hsR : s ∈ Ioo a R := ⟨hs.1, hst.trans_le ht.2⟩
  have hq : c ≤ q := by
    apply (ENNReal.le_div_iff_mul_le (.inl (hG0 s hs)) (.inl (hG_top s hs))).2
    rw [← lintegral_const_mul c hg]
    apply setLIntegral_mono' measurableSet_Ioo
    intro x hx
    exact (ENNReal.le_div_iff_mul_le (.inl (hg0 x ⟨hx.1, hx.2.trans hsR.2⟩))
      (.inl (hg_top x ⟨hx.1, hx.2.trans hsR.2⟩))).1 (hm ⟨hx.1, hx.2.trans hsR.2⟩ hsR hx.2.le)
  have htail : (∫⁻ x in Ico s t, f x ∂μ) ≤ q * ∫⁻ x in Ico s t, g x ∂μ := by
    rw [← lintegral_const_mul q hg]
    apply setLIntegral_mono' measurableSet_Ico
    intro x hx
    exact (ENNReal.div_le_iff (hg0 x ⟨hs.1.trans_le hx.1, hx.2.trans_le ht.2⟩)
      (hg_top x ⟨hs.1.trans_le hx.1, hx.2.trans_le ht.2⟩)).1
      ((hm hsR ⟨hs.1.trans_le hx.1, hx.2.trans_le ht.2⟩ hx.1).trans hq)
  have hsplit : Ioo a s ∪ Ico s t = Ioo a t := Ioo_union_Ico_eq_Ioo hs.1 hst.le
  have hdisj : Disjoint (Ioo a s) (Ico s t) := Set.disjoint_left.2
    fun _ hx hy ↦ (not_le_of_gt hx.2) hy.1
  apply (ENNReal.div_le_iff (hG0 t ht) (hG_top t ht)).2
  rw [← hsplit, lintegral_union measurableSet_Ico hdisj,
    lintegral_union measurableSet_Ico hdisj, mul_add]
  exact add_le_add ((ENNReal.div_mul_cancel (hG0 s hs) (hG_top s hs) :
    q * (∫⁻ x in Ioo a s, g x ∂μ) = ∫⁻ x in Ioo a s, f x ∂μ).symm.le) htail

/-- If the density ratio decreases on each ray, integrating the radial integrals over the
parameter space preserves the comparison with a common radial weight. -/
theorem antitoneOn_lintegral_setLIntegral_Ioo_div {ν : Measure ℝ} {f : α → ℝ → ℝ≥0∞}
    {g : ℝ → ℝ≥0∞} {a R : ℝ} (hg : Measurable g) (hg₀ : ∀ x ∈ Ioo a R, g x ≠ 0)
    (hg_top : ∀ x ∈ Ioo a R, g x ≠ ⊤)
    (hm : ∀ u, AntitoneOn (fun x ↦ f u x / g x) (Ioo a R))
    (hG₀ : ∀ r ∈ Ioc a R, (∫⁻ x in Ioo a r, g x ∂ν) ≠ 0)
    (hG_top : ∀ r ∈ Ioc a R, (∫⁻ x in Ioo a r, g x ∂ν) ≠ ⊤) :
    AntitoneOn (fun r ↦ (∫⁻ u, (∫⁻ x in Ioo a r, f u x ∂ν) ∂μ) /
      (∫⁻ x in Ioo a r, g x ∂ν)) (Ioc a R) := by
  intro s hs t ht hst
  simp only [ENNReal.div_eq_inv_mul]
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (hG₀ t ht)),
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (hG₀ s hs))]
  refine lintegral_mono fun u ↦ ?_
  simpa only [ENNReal.div_eq_inv_mul] using
    antitoneOn_setLIntegral_Ioo_div hg hg₀ hg_top (hm u) hG₀ hG_top hs ht hst

/-- A function whose lower integral is nonzero is bounded below by a positive constant on a
measurable set of positive measure. -/
theorem exists_measurableSet_le_of_lintegral_ne_zero {f : α → ℝ≥0∞} (hf : ∫⁻ x, f x ∂μ ≠ 0) :
    ∃ c ≠ 0, ∃ A, MeasurableSet A ∧ μ A ≠ 0 ∧ ∀ x ∈ A, c ≤ f x := by
  obtain ⟨g, hg, hgf, hfg⟩ := exists_measurable_le_lintegral_eq μ f
  rw [hfg, Ne, lintegral_eq_zero_iff hg] at hf
  have hn : ¬∀ᵐ x ∂μ, g x ≤ 0 := fun h ↦ hf (h.mono fun _ hx ↦ nonpos_iff_eq_zero.1 hx)
  rw [ae_le_const_iff_forall_gt_measure_zero] at hn
  push Not at hn
  obtain ⟨c, hc, hμ⟩ := hn
  exact ⟨c, hc.ne', _, measurableSet_le measurable_const hg, hμ, fun x hx ↦ le_trans hx (hgf x)⟩

end TauCeti
