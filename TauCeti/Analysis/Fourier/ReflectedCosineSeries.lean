/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.Algebra.Order.Interval.Set.Group
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# The cosine series of a reflected function on an interval

For a real function `f` continuous on `[a, b]`, the function `f(x) + f(a + b − x)` takes the same
value at `a` and at `b`, so its `(b − a)`-periodic extension is continuous. That extension is even
about `a`, and its Fourier series is a cosine series: the constant term is
`(2/(b − a)) ∫_a^b f(t) dt`, and the coefficient of `cos(2πk(x − a)/(b − a))` for `k ≥ 1` is
`(4/(b − a)) ∫_a^b f(t) cos(2πk(t − a)/(b − a)) dt`. If these coefficients are summable, the series
converges to `f(x) + f(a + b − x)` on `[a, b]`. The theorems below state this for the unnormalized
integrals, that is, multiplied by `(b − a)/4` and with the constant term on the other side. At the
midpoint this gives the value of `f` itself.

## Main results

* `TauCeti.hasSum_cos_mul_integral_mul_cos`: the cosine series of `f(x) + f(a + b − x)`.
* `TauCeti.hasSum_neg_one_pow_mul_integral_mul_cos`: its value at the midpoint of `[a, b]`.
-/

public section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti

variable {a b : ℝ} {f : ℝ → ℝ}

/-- The exponential `e^{-2πint/(b-a)}` and its reflection in the midpoint of `[a, b]` add up to a
cosine, relative to the left endpoint. -/
private theorem exp_add_exp_reflect (hab : a ≠ b) (n : ℤ) (t : ℝ) :
    cexp (-(2 * π * I * n * t / (b - a))) +
        cexp (-(2 * π * I * n * ((a + b - t : ℝ) : ℂ) / (b - a))) =
      cexp (-(2 * π * I * n * a / (b - a))) *
        (2 * Real.cos (2 * π * n * (t - a) / (b - a)) : ℝ) := by
  have hba : (b - a : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hab.symm
  have h₁ : -(2 * π * I * n * t / (b - a)) =
      -(2 * π * I * n * a / (b - a)) + -(2 * π * n * (t - a) / (b - a)) * I := by ring
  have h₂ : -(2 * π * I * n * ((a + b - t : ℝ) : ℂ) / (b - a)) =
      -(2 * π * I * n * a / (b - a)) + 2 * π * n * (t - a) / (b - a) * I - n * (2 * π * I) := by
    push_cast
    field_simp
    ring
  rw [h₁, h₂, Complex.exp_sub, exp_int_mul_two_pi_mul_I, div_one, Complex.exp_add,
    Complex.exp_add, ← mul_add]
  push_cast
  rw [two_cos, add_comm]

/-- The Fourier coefficients on `[a, b]` of `f(x) + f(a + b − x)`. -/
private theorem fourierCoeffOn_add_reflect (hab : a < b) (hf : ContinuousOn f (Icc a b)) (n : ℤ) :
    AddCircle.fourierCoeffOn hab (fun t ↦ ((f t + f (a + b - t) : ℝ) : ℂ)) n =
      (b - a)⁻¹ * (cexp (-(2 * π * I * n * a / (b - a))) *
        (2 * ∫ t in a..b, f t * Real.cos (2 * π * n * (t - a) / (b - a)) : ℝ)) := by
  have hfi : ContinuousOn f (uIcc a b) := by rwa [uIcc_of_le hab.le]
  have hfc : ContinuousOn (fun t ↦ (f t : ℂ)) (uIcc a b) := continuous_ofReal.comp_continuousOn hfi
  let e : ℝ → ℂ := fun t ↦ cexp (-(2 * π * I * n * t / (b - a)))
  have he : Continuous e := by unfold e; fun_prop
  have he' : Continuous fun t : ℝ ↦ e (a + b - t) := he.comp (by fun_prop)
  have hreflect : ∫ t in a..b, e t * (f (a + b - t) : ℂ) =
      ∫ t in a..b, e (a + b - t) * (f t : ℂ) := by
    have h := intervalIntegral.integral_comp_sub_left (a := a) (b := b)
      (fun t ↦ e (a + b - t) * (f t : ℂ)) (a + b)
    simpa using h
  have hfr : ContinuousOn (fun t ↦ (f (a + b - t) : ℂ)) (uIcc a b) := by
    refine hfc.comp (by fun_prop) fun t ht ↦ ?_
    rw [uIcc_of_le hab.le] at ht ⊢
    exact add_sub_mem_Icc ht
  have h₁ : IntervalIntegrable (fun t ↦ e t * (f t : ℂ)) volume a b :=
    (he.continuousOn.mul hfc).intervalIntegrable
  have h₂ : IntervalIntegrable (fun t ↦ e t * (f (a + b - t) : ℂ)) volume a b :=
    (he.continuousOn.mul hfr).intervalIntegrable
  have h₃ : IntervalIntegrable (fun t ↦ e (a + b - t) * (f t : ℂ)) volume a b :=
    (he'.continuousOn.mul hfc).intervalIntegrable
  rw [fourierCoeffOn_eq_integral_exp, real_smul]
  refine congrArg _ ?_
  calc ∫ t in a..b, e t • ((f t + f (a + b - t) : ℝ) : ℂ)
      = (∫ t in a..b, e t * (f t : ℂ)) + ∫ t in a..b, e t * (f (a + b - t) : ℂ) := by
        rw [← intervalIntegral.integral_add h₁ h₂]
        simp only [smul_eq_mul, ofReal_add, mul_add]
    _ = ∫ t in a..b, cexp (-(2 * π * I * n * a / (b - a))) *
          (2 * (f t * Real.cos (2 * π * n * (t - a) / (b - a))) : ℝ) := by
        rw [hreflect, ← intervalIntegral.integral_add h₁ h₃]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [← add_mul, exp_add_exp_reflect hab.ne]
        push_cast
        ring
    _ = _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
          intervalIntegral.integral_const_mul]

/-- The terms of the Fourier series on `[a, b]` of `f(x) + f(a + b − x)`. -/
private theorem fourier_smul_fourierCoeffOn_add_reflect (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (n : ℤ) (x : ℝ) :
    AddCircle.fourier n (x : AddCircle (b - a)) •
        AddCircle.fourierCoeffOn hab (fun t ↦ ((f t + f (a + b - t) : ℝ) : ℂ)) n =
      2 * (b - a : ℂ)⁻¹ * (∫ t in a..b, f t * Real.cos (2 * π * n * (t - a) / (b - a)) : ℝ) *
        cexp (n * ((2 * π * (x - a) / (b - a) : ℝ) * I)) := by
  rw [fourierCoeffOn_add_reflect hab hf, AddCircle.fourier_coe_apply, smul_eq_mul,
    show (n * ((2 * π * (x - a) / (b - a) : ℝ) * I) : ℂ) = 2 * π * I * n * x / (b - a : ℝ) +
      -(2 * π * I * n * a / (b - a)) by push_cast; ring, Complex.exp_add]
  push_cast
  ring

private theorem norm_fourierCoeffOn_add_reflect (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (n : ℤ) :
    ‖AddCircle.fourierCoeffOn hab (fun t ↦ ((f t + f (a + b - t) : ℝ) : ℂ)) n‖ =
      2 * |b - a|⁻¹ * |∫ t in a..b, f t * Real.cos (2 * π * n * (t - a) / (b - a))| := by
  have h : ‖cexp (-(2 * π * I * n * a / (b - a)))‖ = 1 := by
    rw [show -(2 * π * I * n * a / (b - a)) = (-(2 * π * n * a / (b - a)) : ℝ) * I by
      push_cast; ring, norm_exp_ofReal_mul_I]
  simp only [fourierCoeffOn_add_reflect hab hf, norm_mul, h, norm_real, norm_inv, Real.norm_ofNat,
    Real.norm_eq_abs]
  ring

/-- **The cosine series of a reflected function.** If `f` is continuous on `[a, b]` and its
integrals against `cos(2πk(t − a)/(b − a))`, `k ≥ 1`, are summable, then for `x ∈ [a, b]`
`∑_{k ≥ 1} cos(2πk(x − a)/(b − a)) ∫_a^b f(t) cos(2πk(t − a)/(b − a)) dt` converges to
`(b − a)(f(x) + f(a + b − x))/4 − (1/2) ∫_a^b f(t) dt`. -/
theorem hasSum_cos_mul_integral_mul_cos (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hs : Summable fun k : ℕ ↦
      ∫ t in a..b, f t * Real.cos (2 * π * (k + 1) * (t - a) / (b - a))) {x : ℝ}
    (hx : x ∈ Icc a b) :
    HasSum (fun k : ℕ ↦ Real.cos (2 * π * (k + 1) * (x - a) / (b - a)) *
        ∫ t in a..b, f t * Real.cos (2 * π * (k + 1) * (t - a) / (b - a)))
      ((b - a) / 4 * (f x + f (a + b - x)) - (∫ t in a..b, f t) / 2) := by
  have hba : (b - a : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 hab).ne'
  set C : ℤ → ℝ := fun n ↦ ∫ t in a..b, f t * Real.cos (2 * π * n * (t - a) / (b - a)) with hC
  have hCneg (n : ℤ) : C (-n) = C n := by
    simp only [hC, Int.cast_neg, mul_neg, neg_mul, neg_div, Real.cos_neg]
  have hCk (k : ℕ) : C ((k + 1 : ℕ) : ℤ) =
      ∫ t in a..b, f t * Real.cos (2 * π * (k + 1) * (t - a) / (b - a)) := by simp [hC]
  have hCs : Summable fun k : ℕ ↦ C k :=
    (summable_nat_add_iff 1).1 (by simpa only [hCk] using hs)
  have hCZ : Summable C := hCs.of_nat_of_neg (by simpa only [hCneg] using hCs)
  have hsum := hasSum_fourier_smul_fourierCoeffOn hab
    (f := fun t ↦ ((f t + f (a + b - t) : ℝ) : ℂ))
    (continuous_ofReal.comp_continuousOn (hf.add (hf.comp (by fun_prop)
      fun t ht ↦ add_sub_mem_Icc ht)))
    ((hCZ.abs.mul_left (2 * |b - a|⁻¹)).congr fun n ↦
      (norm_fourierCoeffOn_add_reflect hab hf n).symm)
    hx
  have hterm (n : ℤ) : AddCircle.fourier n (x : AddCircle (b - a)) •
      AddCircle.fourierCoeffOn hab (fun t ↦ ((f t + f (a + b - t) : ℝ) : ℂ)) n =
        2 * (b - a : ℂ)⁻¹ * C n * cexp (n * ((2 * π * (x - a) / (b - a) : ℝ) * I)) :=
    fourier_smul_fourierCoeffOn_add_reflect hab hf n x
  simp only [hterm] at hsum
  -- The terms `n` and `-n` add up to a cosine.
  have h := ((hasSum_nat_add_iff' 1).2 hsum.nat_add_neg).mul_left ((b - a) / 4 : ℂ)
  rw [← hasSum_ofReal]
  convert h using 1
  · ext k
    have harg : 2 * π * (k + 1) * (x - a) / (b - a) =
        (k + 1 : ℕ) * (2 * π * (x - a) / (b - a)) := by push_cast; ring
    rw [← hCk, harg]
    generalize 2 * π * (x - a) / (b - a) = θ
    have hcos := two_cos ((k + 1 : ℕ) * (θ : ℂ))
    simp only [hCneg, Int.cast_neg, Int.cast_natCast, ofReal_mul, ofReal_cos, ofReal_natCast,
      neg_mul, mul_assoc] at hcos ⊢
    linear_combination ((b - a : ℂ) * (b - a : ℂ)⁻¹ * C (k + 1 : ℕ) / 2) * hcos -
      cos ((k + 1 : ℕ) * θ) * C (k + 1 : ℕ) * mul_inv_cancel₀ hba
  · have hC0 : ∫ t in a..b, f t = C 0 := by simp [hC]
    rw [hC0]
    simp only [Finset.sum_range_one, Nat.cast_zero, neg_zero, Int.cast_zero, zero_mul,
      Complex.exp_zero, mul_one]
    push_cast
    field_simp
    ring

/-- The cosine series of `f(x) + f(a + b − x)` at the midpoint of `[a, b]`: the alternating series
of the integrals of `f` against `cos(2πk(t − a)/(b − a))`, `k ≥ 1`, converges to half the
difference between `(b − a) f((a + b)/2)` and `∫_a^b f`. -/
theorem hasSum_neg_one_pow_mul_integral_mul_cos (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hs : Summable fun k : ℕ ↦
      ∫ t in a..b, f t * Real.cos (2 * π * (k + 1) * (t - a) / (b - a))) :
    HasSum (fun k : ℕ ↦ (-1) ^ (k + 1) *
        ∫ t in a..b, f t * Real.cos (2 * π * (k + 1) * (t - a) / (b - a)))
      (((b - a) * f ((a + b) / 2) - ∫ t in a..b, f t) / 2) := by
  have hba := (sub_pos.2 hab).ne'
  convert hasSum_cos_mul_integral_mul_cos hab hf hs (x := (a + b) / 2)
    ⟨by linarith, by linarith⟩ using 1
  · ext k
    rw [show 2 * π * (k + 1) * ((a + b) / 2 - a) / (b - a) = (k + 1 : ℕ) * π by
      push_cast; field_simp; ring, Real.cos_nat_mul_pi]
  · rw [show a + b - (a + b) / 2 = (a + b) / 2 by ring]
    ring

end TauCeti
