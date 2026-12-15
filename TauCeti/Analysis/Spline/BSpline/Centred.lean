/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.Interval

/-!
# Centred cardinal B-splines

The centred cardinal B-spline `M₁` of order one is the indicator function of `[-1/2, 1/2)`, and
`M_{n+2} = M_{n+1} ⋆ M₁`, so that `M_{n+2}(x)` is the integral of `M_{n+1}` over
`[x - 1/2, x + 1/2]`. The function `TauCeti.centredBSpline n` is `M_{n+1}`, of order `n + 1` and
degree `n`. It is nonnegative, supported in `[-(n+1)/2, (n+1)/2]` and continuous for `n ≥ 1`, and
its Fourier integral is a power of the sinc function,

`∫ M_{n+1}(x) e^{-ixω} dx = sinc(ω/2)^{n+1}`.

Compact support together with the decay of the Fourier integral makes these functions, after
dilation and periodization, windows for nonequispaced fast Fourier transforms.

The B-splines `TauCeti.bSpline` on a general knot sequence are defined by the Cox–de Boor
recurrence in `TauCeti.Analysis.Spline.BSpline.Basic`.

## Main definitions

* `TauCeti.centredBSpline n`: the centred cardinal B-spline `M_{n+1}` of order `n + 1`.

## Main results

* `TauCeti.centredBSpline_succ_apply`: `M_{n+2}(x) = ∫ t in (x - 1/2)..(x + 1/2), M_{n+1}(t)`.
* `TauCeti.centredBSpline_one_apply`: `M₂` is the hat function `x ↦ max (1 - |x|) 0`.
* `TauCeti.centredBSpline_nonneg`, `TauCeti.centredBSpline_eq_zero_of_lt_abs`,
  `TauCeti.continuous_centredBSpline`: nonnegativity, support and continuity.
* `TauCeti.fourier_centredBSpline`, `TauCeti.integral_centredBSpline_mul_exp`: the Fourier
  transform, with Mathlib's normalization and as the integral against `e^{-ixω}`.
* `TauCeti.integral_centredBSpline`: the integral over `ℝ` is `1`.

## References

* G. Plonka, D. Potts, G. Steidl and M. Tasche, *Numerical Fourier Analysis*, Birkhäuser, 2018,
  §7.2, (7.29), p. 388, and p. 389.
-/

public section

open Complex MeasureTheory Set
open scoped Convolution FourierTransform Pointwise

namespace TauCeti

/-- The centred cardinal B-spline `M_{n+1}` of order `n + 1`: `M₁` is the indicator function of
`[-1/2, 1/2)`, and `M_{n+2}` is the convolution of `M_{n+1}` with `M₁`. -/
noncomputable def centredBSpline : ℕ → ℝ → ℝ
  | 0 => (Ico (-(1 / 2 : ℝ)) (1 / 2)).indicator 1
  | n + 1 => centredBSpline n ⋆ centredBSpline 0

/-- The centred B-spline of order one is the indicator function of `[-1/2, 1/2)`. -/
@[simp]
theorem centredBSpline_zero :
    centredBSpline 0 = (Ico (-(1 / 2 : ℝ)) (1 / 2)).indicator 1 := by
  rw [centredBSpline]

/-- Raising the order of a centred B-spline by one is convolution with the one of order one. -/
theorem centredBSpline_succ (n : ℕ) :
    centredBSpline (n + 1) = centredBSpline n ⋆ centredBSpline 0 := by
  simp only [centredBSpline]

/-- The centred B-spline of order `n + 2` at `x` is the integral of the one of order `n + 1` over
the interval of length one centred at `x`. -/
theorem centredBSpline_succ_apply (n : ℕ) (x : ℝ) :
    centredBSpline (n + 1) x = ∫ t in (x - 1 / 2)..(x + 1 / 2), centredBSpline n t := by
  rw [centredBSpline_succ, convolution_lsmul, intervalIntegral.integral_of_le (by linarith),
    ← integral_indicator measurableSet_Ioc]
  congr with t
  have hmem : x - t ∈ Ico (-(1 / 2 : ℝ)) (1 / 2) ↔ t ∈ Ioc (x - 1 / 2) (x + 1 / 2) := by
    simp only [mem_Ico, mem_Ioc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  simp only [centredBSpline_zero, indicator_apply, hmem, Pi.one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]

/-- The centred B-spline of order two is the hat function on `[-1, 1]`. -/
theorem centredBSpline_one_apply (x : ℝ) : centredBSpline 1 x = max (1 - |x|) 0 := by
  rw [centredBSpline_succ_apply, centredBSpline_zero,
    intervalIntegral.integral_of_le (by linarith), ← integral_Ico_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Ico, Ico_inter_Ico]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico]
  congr 1
  grind

/-- Centred B-splines are nonnegative. -/
theorem centredBSpline_nonneg (n : ℕ) (x : ℝ) : 0 ≤ centredBSpline n x := by
  induction n generalizing x with
  | zero =>
    rw [centredBSpline_zero]
    exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
  | succ n ih =>
    rw [centredBSpline_succ_apply]
    exact intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ ih t

/-- The centred B-spline of order `n + 1` is supported in `[-(n+1)/2, (n+1)/2]`. -/
theorem support_centredBSpline_subset (n : ℕ) :
    Function.support (centredBSpline n) ⊆ Icc (-((n + 1 : ℝ) / 2)) ((n + 1) / 2) := by
  have h₀ : Function.support (centredBSpline 0) ⊆ Icc (-(1 / 2)) (1 / 2) := by
    rw [centredBSpline_zero]
    exact support_indicator_subset.trans Ico_subset_Icc_self
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    rw [centredBSpline_succ]
    refine (support_convolution_subset _).trans ((add_subset_add ih h₀).trans
      ((Icc_add_Icc_subset _ _ _ _).trans (Icc_subset_Icc ?_ ?_))) <;> push_cast <;> linarith

/-- The centred B-spline of order `n + 1` vanishes for `|x| > (n + 1) / 2`. -/
theorem centredBSpline_eq_zero_of_lt_abs {n : ℕ} {x : ℝ} (hx : (n + 1 : ℝ) / 2 < |x|) :
    centredBSpline n x = 0 := by
  by_contra h
  exact hx.not_ge (abs_le.2 (support_centredBSpline_subset n h))

/-- Centred B-splines have compact support. -/
theorem hasCompactSupport_centredBSpline (n : ℕ) : HasCompactSupport (centredBSpline n) :=
  .of_support_subset_isCompact isCompact_Icc (support_centredBSpline_subset n)

/-- Centred B-splines are integrable. -/
@[fun_prop]
theorem integrable_centredBSpline (n : ℕ) : Integrable (centredBSpline n) := by
  have h₀ : Integrable (centredBSpline 0) := by
    rw [centredBSpline_zero, integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const
  induction n with
  | zero => exact h₀
  | succ n ih =>
    rw [centredBSpline_succ]
    exact ih.integrable_convolution _ h₀

/-- Centred B-splines of order at least two are continuous. -/
@[fun_prop]
theorem continuous_centredBSpline {n : ℕ} (hn : n ≠ 0) : Continuous (centredBSpline n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hi (a b : ℝ) : IntervalIntegrable (centredBSpline n) volume a b :=
    (integrable_centredBSpline n).intervalIntegrable
  have hF := intervalIntegral.continuous_primitive hi 0
  have h : centredBSpline (n + 1) = fun x ↦ (∫ t in (0 : ℝ)..(x + 1 / 2), centredBSpline n t) -
      ∫ t in (0 : ℝ)..(x - 1 / 2), centredBSpline n t := by
    ext x
    rw [centredBSpline_succ_apply, intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]
  rw [Nat.succ_eq_add_one, h]
  exact (hF.comp (by fun_prop)).sub (hF.comp (by fun_prop))

/-- Centred B-splines of order at least two are even. The one of order one is even only away from
the points `±1/2`. -/
@[simp]
theorem centredBSpline_neg {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    centredBSpline n (-x) = centredBSpline n x := by
  have h₀ : ∀ᵐ x, centredBSpline 0 (-x) = centredBSpline 0 x := by
    filter_upwards [Measure.ae_ne volume (1 / 2 : ℝ), Measure.ae_ne volume (-(1 / 2) : ℝ)]
      with x h₁ h₂
    simp only [centredBSpline_zero, indicator_apply, mem_Ico]
    refine if_congr ⟨fun h ↦ ⟨by linarith [h.2], ?_⟩, fun h ↦ ⟨by linarith [h.2], ?_⟩⟩ rfl rfl
    · exact lt_of_le_of_ne (by linarith [h.1]) h₁
    · linarith [lt_of_le_of_ne h.1 h₂.symm]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  induction n generalizing x with
  | zero =>
    rw [Nat.succ_eq_add_one, centredBSpline_succ]
    exact convolution_neg_of_neg_eq _ h₀ h₀
  | succ n ih =>
    rw [Nat.succ_eq_add_one, centredBSpline_succ]
    exact convolution_neg_of_neg_eq _ (.of_forall fun x ↦ ih x n.succ_ne_zero) h₀

/-- The Fourier transform of the centred B-spline of order `n + 1` is
`w ↦ sinc (π w) ^ (n + 1)`. -/
theorem fourier_centredBSpline (n : ℕ) (w : ℝ) :
    𝓕 (fun x ↦ (centredBSpline n x : ℂ)) w = (Real.sinc (Real.pi * w) : ℂ) ^ (n + 1) := by
  have h₀ : 𝓕 (fun x ↦ (centredBSpline 0 x : ℂ)) w = Real.sinc (Real.pi * w) := by
    have hind : (fun x ↦ (centredBSpline 0 x : ℂ)) =ᵐ[volume]
        (Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (1 : ℝ → ℂ) := by
      refine .trans (.of_eq ?_) (indicator_ae_eq_of_ae_eq_set Ico_ae_eq_Icc)
      ext x
      simp [centredBSpline_zero, indicator_apply, apply_ite]
    rw [Real.fourier_congr_ae hind, fourier_indicator_Icc_one (by norm_num)]
    norm_num
  induction n with
  | zero => rw [h₀, zero_add, pow_one]
  | succ n ih =>
    have hconv : (fun x ↦ (centredBSpline (n + 1) x : ℂ)) =
        centredBSpline n ⋆ fun x ↦ (centredBSpline 0 x : ℂ) := by
      ext x
      simp only [centredBSpline_succ, convolution_lsmul, smul_eq_mul, Complex.real_smul,
        ← Complex.ofReal_mul, integral_complex_ofReal]
    rw [hconv, Real.fourier_convolution_eq (integrable_centredBSpline n)
      (integrable_centredBSpline 0).ofReal, ih, h₀, smul_eq_mul, pow_succ _ (n + 1)]

/-- The Fourier integral of the centred B-spline of order `n + 1` is
`∫ M_{n+1}(x) e^{-ixω} dx = sinc(ω/2)^{n+1}`. -/
theorem integral_centredBSpline_mul_exp (n : ℕ) (ω : ℝ) :
    ∫ x, (centredBSpline n x : ℂ) * cexp (-(x * ω * I)) =
      (Real.sinc (ω / 2) : ℂ) ^ (n + 1) := by
  have hw : Real.pi * (ω / (2 * Real.pi)) = ω / 2 := by field_simp
  rw [← hw, ← fourier_centredBSpline, Real.fourier_real_eq_integral_exp_smul]
  congr with x
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  field_simp

/-- The integral of a centred B-spline over `ℝ` is `1`. -/
@[simp]
theorem integral_centredBSpline (n : ℕ) : ∫ x, centredBSpline n x = 1 := by
  have h := integral_centredBSpline_mul_exp n 0
  simp only [ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, zero_div,
    Real.sinc_zero, ofReal_one, one_pow, integral_complex_ofReal] at h
  exact_mod_cast h

end TauCeti
