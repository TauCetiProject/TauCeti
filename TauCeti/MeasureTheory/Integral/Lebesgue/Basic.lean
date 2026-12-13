/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Additional lemmas for the lower Lebesgue integral

This file records null-measurable monotonicity and constant lower bounds for set Lebesgue integrals,
extending Mathlib's `MeasureTheory.setLIntegral_mono_ae'` and `MeasureTheory.setLIntegral_mono'`
from `MeasurableSet` to `NullMeasurableSet` (parallel to `MeasureTheory.setLIntegral_congr_fun_ae₀`
and `MeasureTheory.setLIntegral_congr_fun₀`). It also records the matching upper bound: if
`μ t ≤ m` and `f x · m ≤ w` on `t`, then `∫_t f dμ ≤ w`, with no measurability assumptions.

## Main statements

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
* `MeasureTheory.exists_measurable_le_lintegral_rpow_eq`: every `f : α → ℝ≥0∞` has a measurable
  minorant `g ≤ f` with `∫⁻ g ^ p = ∫⁻ f ^ p`, for `p ≥ 0`.
* `TauCeti.lintegral_div_const_rpow`: dividing by a constant `t ≠ 0` scales the integral of a
  `p`-th power, `p ≥ 0`, by `t⁻ᵖ`: `∫⁻ (h / t) ^ p ∂μ = (t ^ p)⁻¹ ∫⁻ h ^ p ∂μ`.
-/

public section

namespace TauCeti

open Filter MeasureTheory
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

end TauCeti
