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
import Mathlib.Algebra.Order.Interval.Set.Group
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.Interval

/-!
# Centred cardinal B-splines

The centred cardinal B-spline `M₁` of order one is the indicator function of `[-1/2, 1/2)`, and
`M_{n+2} = M_{n+1} ⋆ M₁`, so that `M_{n+2}(x)` is the integral of `M_{n+1}` over
`[x - 1/2, x + 1/2]`. The function `TauCeti.centeredBSpline n` is `M_{n+1}`, of order `n + 1` and
degree `n`. It is nonnegative, supported in `[-(n+1)/2, (n+1)/2]` and continuous for `n ≥ 1`, and
its Fourier integral is a power of the sinc function,

`∫ M_{n+1}(x) e^{-ixω} dx = sinc(ω/2)^{n+1}`.

Compact support together with the decay of the Fourier integral makes these functions, after
dilation and periodization, windows for nonequispaced fast Fourier transforms.

The B-splines `TauCeti.bSpline` on a general knot sequence are defined by the Cox–de Boor
recurrence in `TauCeti.Analysis.Spline.BSpline.Basic`.

## Main definitions

* `TauCeti.centeredBSpline n`: the centred cardinal B-spline `M_{n+1}` of order `n + 1`.

## Main results

* `TauCeti.centeredBSpline_succ_apply`: `M_{n+2}(x) = ∫ t in (x - 1/2)..(x + 1/2), M_{n+1}(t)`.
* `TauCeti.centeredBSpline_one_apply`: `M₂` is the hat function `x ↦ max (1 - |x|) 0`.
* `TauCeti.centeredBSpline_nonneg`, `TauCeti.centeredBSpline_eq_zero_of_lt_abs`,
  `TauCeti.continuous_centeredBSpline`: nonnegativity, support and continuity.
* `TauCeti.mem_Ico_of_centeredBSpline_ne_zero`: the half-open support interval
  `[-(n+1)/2, (n+1)/2)`, which also covers the indicator `M₁`.
* `TauCeti.fourier_centeredBSpline`, `TauCeti.integral_centeredBSpline_mul_exp`: the Fourier
  transform, with Mathlib's normalization and as the integral against `e^{-ixω}`.
* `TauCeti.integral_centeredBSpline`: the integral over `ℝ` is `1`.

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
noncomputable def centeredBSpline : ℕ → ℝ → ℝ
  | 0 => (Ico (-(1 / 2 : ℝ)) (1 / 2)).indicator 1
  | n + 1 => centeredBSpline n ⋆ centeredBSpline 0

/-- The centred B-spline of order one is the indicator function of `[-1/2, 1/2)`. -/
@[simp]
theorem centeredBSpline_zero :
    centeredBSpline 0 = (Ico (-(1 / 2 : ℝ)) (1 / 2)).indicator 1 := by
  rw [centeredBSpline]

/-- Raising the order of a centred B-spline by one is convolution with the one of order one. -/
theorem centeredBSpline_succ (n : ℕ) :
    centeredBSpline (n + 1) = centeredBSpline n ⋆ centeredBSpline 0 := by
  simp only [centeredBSpline]

/-- The centred B-spline of order `n + 2` at `x` is the integral of the one of order `n + 1` over
the interval of length one centred at `x`. -/
theorem centeredBSpline_succ_apply (n : ℕ) (x : ℝ) :
    centeredBSpline (n + 1) x = ∫ t in (x - 1 / 2)..(x + 1 / 2), centeredBSpline n t := by
  rw [centeredBSpline_succ, convolution_lsmul, intervalIntegral.integral_of_le (by linarith),
    ← integral_indicator measurableSet_Ioc]
  congr with t
  have hmem : x - t ∈ Ico (-(1 / 2 : ℝ)) (1 / 2) ↔ t ∈ Ioc (x - 1 / 2) (x + 1 / 2) := by
    rw [sub_mem_Ico_iff_right, sub_neg_eq_add]
  simp only [centeredBSpline_zero, indicator_apply, hmem, Pi.one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]

/-- The centred B-spline of order two is the hat function on `[-1, 1]`. -/
theorem centeredBSpline_one_apply (x : ℝ) : centeredBSpline 1 x = max (1 - |x|) 0 := by
  rw [centeredBSpline_succ_apply, centeredBSpline_zero,
    intervalIntegral.integral_of_le (by linarith), ← integral_Ico_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Ico, Ico_inter_Ico]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico]
  congr 1
  grind

/-- Centred B-splines are nonnegative. -/
theorem centeredBSpline_nonneg (n : ℕ) (x : ℝ) : 0 ≤ centeredBSpline n x := by
  induction n generalizing x with
  | zero =>
    rw [centeredBSpline_zero]
    exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
  | succ n ih =>
    rw [centeredBSpline_succ_apply]
    exact intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ ih t

/-- The centred B-spline of order `n + 1` is supported in `[-(n+1)/2, (n+1)/2]`. -/
theorem support_centeredBSpline_subset (n : ℕ) :
    Function.support (centeredBSpline n) ⊆ Icc (-((n + 1 : ℝ) / 2)) ((n + 1) / 2) := by
  have h₀ : Function.support (centeredBSpline 0) ⊆ Icc (-(1 / 2)) (1 / 2) := by
    rw [centeredBSpline_zero]
    exact support_indicator_subset.trans Ico_subset_Icc_self
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    rw [centeredBSpline_succ]
    refine (support_convolution_subset _).trans ((add_subset_add ih h₀).trans
      ((Icc_add_Icc_subset _ _ _ _).trans (Icc_subset_Icc ?_ ?_))) <;> push_cast <;> linarith

/-- The centred B-spline of order `n + 1` vanishes for `|x| > (n + 1) / 2`. -/
theorem centeredBSpline_eq_zero_of_lt_abs {n : ℕ} {x : ℝ} (hx : (n + 1 : ℝ) / 2 < |x|) :
    centeredBSpline n x = 0 := by
  by_contra h
  exact hx.not_ge (abs_le.2 (support_centeredBSpline_subset n h))

/-- Centred B-splines have compact support. -/
theorem hasCompactSupport_centeredBSpline (n : ℕ) : HasCompactSupport (centeredBSpline n) :=
  .of_support_subset_isCompact isCompact_Icc (support_centeredBSpline_subset n)

/-- Centred B-splines are integrable. -/
@[fun_prop]
theorem integrable_centeredBSpline (n : ℕ) : Integrable (centeredBSpline n) := by
  have h₀ : Integrable (centeredBSpline 0) := by
    rw [centeredBSpline_zero, integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const
  induction n with
  | zero => exact h₀
  | succ n ih =>
    rw [centeredBSpline_succ]
    exact ih.integrable_convolution _ h₀

/-- Centred B-splines of order at least two are continuous. -/
@[fun_prop]
theorem continuous_centeredBSpline {n : ℕ} (hn : n ≠ 0) : Continuous (centeredBSpline n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hi (a b : ℝ) : IntervalIntegrable (centeredBSpline n) volume a b :=
    (integrable_centeredBSpline n).intervalIntegrable
  have hF := intervalIntegral.continuous_primitive hi 0
  have h : centeredBSpline (n + 1) = fun x ↦ (∫ t in (0 : ℝ)..(x + 1 / 2), centeredBSpline n t) -
      ∫ t in (0 : ℝ)..(x - 1 / 2), centeredBSpline n t := by
    ext x
    rw [centeredBSpline_succ_apply, intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]
  rw [Nat.succ_eq_add_one, h]
  exact (hF.comp (by fun_prop)).sub (hF.comp (by fun_prop))

/-- Where the centred B-spline of order `n + 1` does not vanish, its argument lies in the half-open
interval `[-(n+1)/2, (n+1)/2)`. The half-open form covers the indicator function `M₁` of
`[-1/2, 1/2)` (`n = 0`); for `n ≥ 1` the spline also vanishes at the right endpoint. -/
theorem mem_Ico_of_centeredBSpline_ne_zero {n : ℕ} {y : ℝ} (hy : centeredBSpline n y ≠ 0) :
    y ∈ Ico (-((n + 1 : ℝ) / 2)) ((n + 1) / 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [indicator_apply] using hy
  obtain ⟨h₁, h₂⟩ := support_centeredBSpline_subset n hy
  refine ⟨h₁, h₂.lt_of_ne ?_⟩
  rintro rfl
  -- the spline vanishes on `((n+1)/2, ∞)`, hence by continuity on its closure
  have hzero : Ioi ((n + 1 : ℝ) / 2) ⊆ {x | centeredBSpline n x = 0} := fun x hx ↦
    centeredBSpline_eq_zero_of_lt_abs (hx.trans_le (le_abs_self x))
  refine hy ((isClosed_eq (continuous_centeredBSpline hn) continuous_const).closure_subset_iff.2
    hzero ?_)
  rw [closure_Ioi]
  exact mem_Ici.2 le_rfl

/-- Centred B-splines of order at least two are even. The one of order one is even only away from
the points `±1/2`. -/
@[simp]
theorem centeredBSpline_neg {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    centeredBSpline n (-x) = centeredBSpline n x := by
  have h₀ : ∀ᵐ x, centeredBSpline 0 (-x) = centeredBSpline 0 x := by
    filter_upwards [indicator_ae_eq_of_ae_eq_set (f := (1 : ℝ → ℝ))
      (Ico_ae_eq_Ioc (μ := volume) (a := -(1 / 2 : ℝ)) (b := 1 / 2)).symm] with x hx
    rw [centeredBSpline_zero, ← hx]
    simp only [indicator_apply, neg_mem_Ico_iff, neg_neg, Pi.one_apply]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  induction n generalizing x with
  | zero =>
    rw [Nat.succ_eq_add_one, centeredBSpline_succ]
    exact convolution_neg_of_neg_eq _ h₀ h₀
  | succ n ih =>
    rw [Nat.succ_eq_add_one, centeredBSpline_succ]
    exact convolution_neg_of_neg_eq _ (.of_forall fun x ↦ ih x n.succ_ne_zero) h₀

/-- The Fourier transform of the centred B-spline of order `n + 1` is
`w ↦ sinc (π w) ^ (n + 1)`. -/
theorem fourier_centeredBSpline (n : ℕ) (w : ℝ) :
    𝓕 (fun x ↦ (centeredBSpline n x : ℂ)) w = (Real.sinc (Real.pi * w) : ℂ) ^ (n + 1) := by
  have h₀ : 𝓕 (fun x ↦ (centeredBSpline 0 x : ℂ)) w = Real.sinc (Real.pi * w) := by
    have hind : (fun x ↦ (centeredBSpline 0 x : ℂ)) =ᵐ[volume]
        (Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (1 : ℝ → ℂ) := by
      refine .trans (.of_eq ?_) (indicator_ae_eq_of_ae_eq_set Ico_ae_eq_Icc)
      ext x
      simp [centeredBSpline_zero, indicator_apply, apply_ite]
    rw [Real.fourier_congr_ae hind, fourier_indicator_Icc_one (by norm_num)]
    norm_num
  induction n with
  | zero => rw [h₀, zero_add, pow_one]
  | succ n ih =>
    have hconv : (fun x ↦ (centeredBSpline (n + 1) x : ℂ)) =
        centeredBSpline n ⋆ fun x ↦ (centeredBSpline 0 x : ℂ) := by
      ext x
      simp only [centeredBSpline_succ, convolution_lsmul, smul_eq_mul, Complex.real_smul,
        ← Complex.ofReal_mul, integral_complex_ofReal]
    rw [hconv, Real.fourier_convolution_eq (integrable_centeredBSpline n)
      (integrable_centeredBSpline 0).ofReal, ih, h₀, smul_eq_mul, pow_succ _ (n + 1)]

/-- The Fourier integral of the centred B-spline of order `n + 1` is
`∫ M_{n+1}(x) e^{-ixω} dx = sinc(ω/2)^{n+1}`. -/
theorem integral_centeredBSpline_mul_exp (n : ℕ) (ω : ℝ) :
    ∫ x, (centeredBSpline n x : ℂ) * cexp (-(x * ω * I)) =
      (Real.sinc (ω / 2) : ℂ) ^ (n + 1) := by
  have hw : Real.pi * ((2 * Real.pi)⁻¹ * ω) = ω / 2 := by field_simp
  have h := integral_exp_smul_eq_fourier (fun x ↦ (centeredBSpline n x : ℂ)) ω
  rw [smul_eq_mul, fourier_centeredBSpline, hw] at h
  simpa [mul_comm] using h

/-- The integral of a centred B-spline over `ℝ` is `1`. -/
@[simp]
theorem integral_centeredBSpline (n : ℕ) : ∫ x, centeredBSpline n x = 1 := by
  have h := integral_centeredBSpline_mul_exp n 0
  simp only [ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, zero_div,
    Real.sinc_zero, ofReal_one, one_pow, integral_complex_ofReal] at h
  exact_mod_cast h

end TauCeti
