/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomPolynomial.Kac.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Bounds
import TauCeti.Analysis.SpecialFunctions.Integrals.HalfLineRational
import TauCeti.Analysis.SpecialFunctions.PolynomialExp

/-!
# The numerical value of Kac's constant

The mean number of real zeros of a polynomial of degree `n` with independent standard normal
coefficients is `(2/π) log n + C₁ + o(1)`, where `C₁` is `TauCeti.kacConstant`. This file computes
the first four decimals of `C₁`: `0.6257 < C₁ < 0.6258`.

Write `ψ(x) = (1/x² − 1/sinh² x)^{1/2}`. For every `R > 0`,

`C₁ = (2/π) (log 2 − log R + ∫₀ᴿ ψ + ∫_R^∞ (ψ(x) − 1/x) dx)`,

and we take `R = 4`. For `x ≥ 4` the integrand `ψ(x) − 1/x` lies between `−2.02 x e^{−2x}` and
`−2 x e^{−2x}`. On each of `[0, 2]`, `[2, 3]` and `[3, 4]` we enclose `ψ(x)` between two polynomials
of degree four in `x²`. With the partial sums of the power series of `sinh²`, such an enclosure is
an inequality between polynomials in `y = x²` on an interval `[a, b]`. We prove it by writing the
difference of its two sides as a homogeneous polynomial in `y − a` and `b − y`, that is, in the
Bernstein basis, where all its coefficients are nonnegative.

## Main results

* `TauCeti.kacConstant_eq_integral_add_integral`: the formula for `C₁` with a cut at `R`.
* `TauCeti.kacConstant_gt_d4`, `TauCeti.kacConstant_lt_d4`: `0.6257 < C₁ < 0.6258`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. (N.S.) 32 (1995), 1–37, Theorem 2.2, which gives `C₁ ≈ 0.6257358072`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped Nat

namespace TauCeti

/-- The function `ψ(x) = (1/x² − 1/sinh² x)^{1/2}` in the integrand of `TauCeti.kacConstant`. -/
private def profile (x : ℝ) : ℝ := √(1 / x ^ 2 - 1 / sinh x ^ 2)

/-! ### Cutting the integral at `R` -/

private theorem intervalIntegrable_one_div_add_one {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (fun x : ℝ ↦ 1 / (x + 1)) volume 0 R :=
  ContinuousOn.intervalIntegrable_of_Icc hR
    (continuousOn_const.div (by fun_prop) fun x hx ↦ by linarith [hx.1])

private theorem intervalIntegrable_profile {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable profile volume 0 R := by
  have h := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2
    (integrableOn_kacConstant_integrand.mono_set Ioc_subset_Ioi_self)).add
    (intervalIntegrable_one_div_add_one hR)
  exact h.congr fun x _ ↦ by simp [profile]

private theorem integrableOn_profile_sub {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x ↦ profile x - 1 / x) (Ioi R) := by
  refine ((integrableOn_kacConstant_integrand.mono_set (Ioi_subset_Ioi hR.le)).sub
    (integrableOn_Ioi_one_div_mul_add hR (r := 1) (by positivity))).congr_fun
      (fun x (hx : R < x) ↦ ?_) measurableSet_Ioi
  have := hR.trans hx
  simp only [Pi.sub_apply, profile]
  field_simp
  ring

private theorem integral_profile_sub_eq {R : ℝ} (hR : 0 < R) :
    ∫ x in Ioi 0, (profile x - 1 / (x + 1)) =
      (∫ x in (0 : ℝ)..R, profile x) - log R + ∫ x in Ioi R, (profile x - 1 / x) := by
  have hint : IntegrableOn (fun x ↦ profile x - 1 / (x + 1)) (Ioi 0) :=
    integrableOn_kacConstant_integrand
  have hhead : ∫ x in (0 : ℝ)..R, (profile x - 1 / (x + 1)) =
      (∫ x in (0 : ℝ)..R, profile x) - log (R + 1) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_profile hR.le)
      (intervalIntegrable_one_div_add_one hR.le),
      intervalIntegral.integral_comp_add_right (fun x ↦ 1 / x) 1, zero_add,
      integral_one_div_of_pos one_pos (by positivity), div_one]
  have htail : ∫ x in Ioi R, (profile x - 1 / (x + 1)) =
      (∫ x in Ioi R, (profile x - 1 / x)) + (log (R + 1) - log R) := by
    have hlog := integral_Ioi_one_div_mul_add hR (r := 1) (by positivity) one_ne_zero
    rw [div_one] at hlog
    rw [← hlog, ← integral_add (integrableOn_profile_sub hR)
      (integrableOn_Ioi_one_div_mul_add hR (by positivity))]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : R < x) ↦ ?_
    have := hR.trans hx
    field_simp
    ring
  rw [← intervalIntegral.integral_interval_add_Ioi hint (hint.mono_set (Ioi_subset_Ioi hR.le)),
    hhead, htail]
  ring

/-- **Kac's constant with a cut at `R`.** For every `R > 0`, the constant `C₁` is
`(2/π) (log 2 − log R + ∫₀ᴿ ψ + ∫_R^∞ (ψ(x) − 1/x) dx)`, where `ψ(x) = (1/x² − 1/sinh² x)^{1/2}`. -/
theorem kacConstant_eq_integral_add_integral {R : ℝ} (hR : 0 < R) :
    kacConstant = 2 / π * (log 2 - log R + (∫ x in (0 : ℝ)..R, √(1 / x ^ 2 - 1 / sinh x ^ 2)) +
      ∫ x in Ioi R, (√(1 / x ^ 2 - 1 / sinh x ^ 2) - 1 / x)) := by
  have h := integral_profile_sub_eq hR
  simp only [profile] at h
  rw [kacConstant_def, h]
  ring

/-! ### The tail -/

/-- `1/sinh² x = 4 e^{−2x} / (1 − e^{−2x})²`. -/
private theorem one_div_sinh_sq (x : ℝ) :
    1 / sinh x ^ 2 = 4 * rexp (-2 * x) / (1 - rexp (-2 * x)) ^ 2 := by
  have h : sinh x ^ 2 = rexp (2 * x) * (1 - rexp (-2 * x)) ^ 2 / 4 := by
    have h2 : rexp (-2 * x) = rexp (-x) * rexp (-x) := by rw [← exp_add]; ring_nf
    have h1 : rexp (2 * x) = rexp x * rexp x := by rw [← exp_add]; ring_nf
    have h3 : rexp x * (1 - rexp (-x) * rexp (-x)) = rexp x - rexp (-x) := by
      have h4 : rexp x * rexp (-x) = 1 := by rw [← exp_add]; simp
      linear_combination -rexp (-x) * h4
    rw [sinh_eq, h1, h2, ← h3]
    ring
  rw [h, neg_mul, exp_neg]
  field_simp

private theorem exp_neg_eight_mem_Ioo : rexp (-8) ∈ Ioo 0.000335 0.000336 := by
  have h : rexp (-8) = rexp (-1) ^ 8 := by rw [← exp_natCast_mul]; norm_num
  rw [h]
  constructor
  · calc (0.000335 : ℝ) < 0.36787 ^ 8 := by norm_num
      _ < rexp (-1) ^ 8 := by gcongr; exact lt_trans (by norm_num) exp_neg_one_gt_d9
  · calc rexp (-1) ^ 8 < (0.3679 : ℝ) ^ 8 := by
          gcongr; exact exp_neg_one_lt_d9.trans (by norm_num)
      _ < 0.000336 := by norm_num

/-- For `x ≥ 4` the integrand of the tail lies between `−2.02 x e^{−2x}` and `−2 x e^{−2x}`. -/
private theorem profile_sub_mem_Icc {x : ℝ} (hx : 4 ≤ x) :
    profile x - 1 / x ∈ Icc (-2.02 * (x * rexp (-2 * x))) (-2 * (x * rexp (-2 * x))) := by
  have hx0 : 0 < x := by linarith
  have hE0 := exp_pos (-2 * x)
  -- `E = e^{−2x}` and `x² E` are small
  have hE : rexp (-2 * x) ≤ 1 / 1000 := by
    have : rexp (-2 * x) ≤ rexp (-8) := exp_le_exp.2 (by linarith)
    linarith [exp_neg_eight_mem_Ioo.2]
  have hxE : x ^ 2 * rexp (-2 * x) ≤ 0.006 := by
    have h1 : x ≤ 4 * rexp (x - 4) := by linarith [add_one_le_exp (x - 4)]
    have h2 : rexp (x - 4) ^ 2 * rexp (-2 * x) = rexp (-8) := by
      rw [← exp_natCast_mul, ← exp_add]
      congr 1
      push_cast
      ring
    calc x ^ 2 * rexp (-2 * x) ≤ (4 * rexp (x - 4)) ^ 2 * rexp (-2 * x) := by gcongr
      _ = 16 * rexp (-8) := by rw [← h2]; ring
      _ ≤ 0.006 := by linarith [exp_neg_eight_mem_Ioo.2]
  rw [profile, one_div_sinh_sq]
  set E := rexp (-2 * x)
  have hsq : 0 < (1 - E) ^ 2 := pow_pos (by linarith) 2
  constructor
  · rw [le_sub_iff_add_le]
    refine le_sqrt_of_sq_le ?_
    have h1 : 4 * E / (1 - E) ^ 2 ≤ 4.04 * E - 2.02 ^ 2 * x ^ 2 * E ^ 2 := by
      rw [div_le_iff₀ hsq]
      nlinarith [mul_nonneg hE0.le (sq_nonneg x), mul_nonneg hE0.le hE0.le,
        mul_le_mul_of_nonneg_left hxE hE0.le]
    have h2 : (-2.02 * (x * E) + 1 / x) ^ 2 =
        1 / x ^ 2 - (4.04 * E - 2.02 ^ 2 * x ^ 2 * E ^ 2) := by
      field_simp
      ring
    rw [h2]
    linarith
  · rw [sub_le_iff_le_add]
    refine sqrt_le_iff.2 ⟨?_, ?_⟩
    · have h1 : -2 * (x * E) + 1 / x = (1 - 2 * (x ^ 2 * E)) / x := by field_simp; ring
      rw [h1]
      exact div_nonneg (by linarith) hx0.le
    · have h1 : 4 * E ≤ 4 * E / (1 - E) ^ 2 := by
        rw [le_div_iff₀ hsq]
        nlinarith [mul_nonneg hE0.le hE0.le]
      have h2 : (-2 * (x * E) + 1 / x) ^ 2 = 1 / x ^ 2 - 4 * E + 4 * x ^ 2 * E ^ 2 := by
        field_simp
        ring
      rw [h2]
      have : 0 ≤ 4 * x ^ 2 * E ^ 2 := by positivity
      linarith

/-- The integral over `[4, ∞)` of `ψ(x) − 1/x`. -/
private theorem integral_Ioi_four_profile_sub_mem_Icc :
    ∫ x in Ioi 4, (profile x - 1 / x) ∈
      Icc (-4.545 * rexp (-8)) (-4.5 * rexp (-8)) := by
  have hint := Polynomial.integrableOn_eval_mul_exp_neg_mul_Ioi Polynomial.X 4 two_pos
  simp only [Polynomial.eval_X] at hint
  have hlow := setIntegral_mono_on (hint.const_mul (-2.02)) (integrableOn_profile_sub four_pos)
    measurableSet_Ioi fun x hx ↦ (profile_sub_mem_Icc (le_of_lt hx)).1
  have hup := setIntegral_mono_on (integrableOn_profile_sub four_pos) (hint.const_mul (-2))
    measurableSet_Ioi fun x hx ↦ (profile_sub_mem_Icc (le_of_lt hx)).2
  rw [integral_const_mul, integral_Ioi_mul_exp_neg_mul 4 two_pos] at hlow hup
  norm_num at hlow hup ⊢
  constructor <;> linarith

/-! ### Polynomial bounds on `[0, 4]` -/

/-- The sum of the first nine terms of the power series of `sinh² x / x²` in `y = x²`, made
homogeneous of degree `8` in `w` and `z`: its value at `w = 1`, `z = x²` is the sum itself. -/
private def sinhSqSum (w z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 9, 2 ^ (2 * k + 1) / (2 * k + 2)! * z ^ k * w ^ (8 - k)

/-- The homogeneous polynomial `∑ i, c i w^(4 - i) z^i` of degree `4`. -/
private def quartic (c : Fin 5 → ℝ) (w z : ℝ) : ℝ :=
  c 0 * w ^ 4 + c 1 * w ^ 3 * z + c 2 * w ^ 2 * z ^ 2 + c 3 * w * z ^ 3 + c 4 * z ^ 4

private theorem quartic_mul (c : Fin 5 → ℝ) (w y : ℝ) :
    quartic c w (w * y) = w ^ 4 * quartic c 1 y := by
  simp only [quartic]
  ring

private theorem sinhSqSum_mul (w y : ℝ) : sinhSqSum w (w * y) = w ^ 8 * sinhSqSum 1 y := by
  simp only [sinhSqSum, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- `sinh² x / x²` lies between its partial sum and the partial sum plus `2²⁰ x¹⁸ / 20!`. -/
private theorem sinh_sq_mem_Icc {x : ℝ} (hx : x ^ 2 ≤ 16) :
    sinh x ^ 2 ∈ Icc (x ^ 2 * sinhSqSum 1 (x ^ 2))
      (x ^ 2 * (sinhSqSum 1 (x ^ 2) + 2 ^ 20 / 20 ! * (x ^ 2) ^ 9)) := by
  have hcosh : sinh x ^ 2 = (cosh (2 * x) - 1) / 2 := by rw [cosh_two_mul, cosh_sq]; ring
  have hsum : ∑ k ∈ Finset.range 10, (2 * x) ^ (2 * k) / (2 * k)! =
      1 + 2 * (x ^ 2 * sinhSqSum 1 (x ^ 2)) := by
    simp only [sinhSqSum, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  have hlow := sum_le_hasSum (Finset.range 10)
    (fun k _ ↦ div_nonneg ((even_two_mul k).pow_nonneg _) (Nat.cast_nonneg _))
    (hasSum_cosh (2 * x))
  have hup := cosh_le_sum_range_add (x := 2 * x) (n := 10) (by norm_num; linarith)
  rw [hsum] at hlow hup
  rw [hcosh]
  constructor
  · linarith
  · have : (2 * x) ^ (2 * 10) / ((2 * 10)! : ℝ) = x ^ 2 * (2 ^ 20 / 20 ! * (x ^ 2) ^ 9) := by ring
    linarith

/-- A polynomial lower bound for `ψ` on `x² ∈ [a, b]` from a polynomial inequality in
`u = x² − a` and `v = b − x²`. -/
private theorem quartic_le_profile {c : Fin 5 → ℝ} {a b : ℝ} (hb : b ≤ 16)
    (h : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → (u + v) ^ 17 ≤ sinhSqSum (u + v) (a * v + b * u) *
      ((u + v) ^ 9 - (a * v + b * u) * quartic c (u + v) (a * v + b * u) ^ 2))
    {x : ℝ} (hx : 0 < x) (hax : a < x ^ 2) (hxb : x ^ 2 ≤ b) :
    quartic c 1 (x ^ 2) ≤ profile x := by
  have hab : 0 < b - a := by linarith
  have hsinh : 0 < sinh x ^ 2 := by have := sinh_pos_iff.2 hx; positivity
  have hS0 : 0 < sinhSqSum 1 (x ^ 2) := Finset.sum_pos (fun k _ ↦ by positivity) (by simp)
  have hS := (sinh_sq_mem_Icc (hxb.trans hb)).1
  have h := h (x ^ 2 - a) (b - x ^ 2) (by linarith) (by linarith)
  rw [show x ^ 2 - a + (b - x ^ 2) = b - a by ring,
    show a * (b - x ^ 2) + b * (x ^ 2 - a) = (b - a) * x ^ 2 by ring, quartic_mul,
    sinhSqSum_mul] at h
  have h1 : 1 ≤ sinhSqSum 1 (x ^ 2) * (1 - x ^ 2 * quartic c 1 (x ^ 2) ^ 2) := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hab 17)
    linear_combination h
  have h2 : 0 < 1 - x ^ 2 * quartic c 1 (x ^ 2) ^ 2 :=
    (mul_pos_iff_of_pos_left hS0).1 (one_pos.trans_le h1)
  refine le_sqrt_of_sq_le ?_
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hsinh]
  have h3 : 1 / x ^ 2 - quartic c 1 (x ^ 2) ^ 2 =
      (1 - x ^ 2 * quartic c 1 (x ^ 2) ^ 2) / x ^ 2 := by field_simp
  rw [h3, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hS h2.le, mul_le_mul_of_nonneg_left h1 (sq_nonneg x)]

/-- A polynomial upper bound for `ψ` on `x² ∈ [a, b]` from two polynomial inequalities in
`u = x² − a` and `v = b − x²`. -/
private theorem profile_le_quartic {c : Fin 5 → ℝ} {a b : ℝ} (hb : b ≤ 16)
    (hc : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ quartic c (u + v) (a * v + b * u))
    (h : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      ((u + v) * sinhSqSum (u + v) (a * v + b * u) + 2 ^ 20 / 20 ! * (a * v + b * u) ^ 9) *
        ((u + v) ^ 9 - (a * v + b * u) * quartic c (u + v) (a * v + b * u) ^ 2) ≤ (u + v) ^ 18)
    {x : ℝ} (hx : 0 < x) (hax : a < x ^ 2) (hxb : x ^ 2 ≤ b) :
    profile x ≤ quartic c 1 (x ^ 2) := by
  have hab : 0 < b - a := by linarith
  have hsinh : 0 < sinh x ^ 2 := by have := sinh_pos_iff.2 hx; positivity
  have hS := (sinh_sq_mem_Icc (hxb.trans hb)).2
  have hw : x ^ 2 - a + (b - x ^ 2) = b - a := by ring
  have hz : a * (b - x ^ 2) + b * (x ^ 2 - a) = (b - a) * x ^ 2 := by ring
  have hc := hc (x ^ 2 - a) (b - x ^ 2) (by linarith) (by linarith)
  have h := h (x ^ 2 - a) (b - x ^ 2) (by linarith) (by linarith)
  rw [hw, hz, quartic_mul] at hc h
  rw [sinhSqSum_mul] at h
  have h1 : (sinhSqSum 1 (x ^ 2) + 2 ^ 20 / 20 ! * (x ^ 2) ^ 9) *
      (1 - x ^ 2 * quartic c 1 (x ^ 2) ^ 2) ≤ 1 := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hab 18)
    linear_combination h
  refine sqrt_le_iff.2 ⟨nonneg_of_mul_nonneg_right hc (pow_pos hab 4), ?_⟩
  rw [sub_le_iff_le_add', ← sub_le_iff_le_add, le_div_iff₀ hsinh]
  have h3 : 1 / x ^ 2 - quartic c 1 (x ^ 2) ^ 2 =
      (1 - x ^ 2 * quartic c 1 (x ^ 2) ^ 2) / x ^ 2 := by field_simp
  rw [h3, div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
  rcases le_total (1 - x ^ 2 * quartic c 1 (x ^ 2) ^ 2) 0 with h2 | h2
  · exact (mul_nonpos_of_nonpos_of_nonneg h2 hsinh.le).trans (sq_nonneg x)
  · nlinarith [mul_le_mul_of_nonneg_left hS h2, mul_le_mul_of_nonneg_left h1 (sq_nonneg x)]

private theorem integral_quartic (c : Fin 5 → ℝ) (A B : ℝ) :
    ∫ x in A..B, quartic c 1 (x ^ 2) = c 0 * (B - A) + c 1 * (B ^ 3 - A ^ 3) / 3 +
      c 2 * (B ^ 5 - A ^ 5) / 5 + c 3 * (B ^ 7 - A ^ 7) / 7 + c 4 * (B ^ 9 - A ^ 9) / 9 := by
  have hderiv (x : ℝ) : HasDerivAt (fun x ↦ c 0 * x + c 1 * x ^ 3 / 3 + c 2 * x ^ 5 / 5 +
      c 3 * x ^ 7 / 7 + c 4 * x ^ 9 / 9) (quartic c 1 (x ^ 2)) x := by
    refine ((((((hasDerivAt_id' x).const_mul (c 0)).fun_add
      (((hasDerivAt_pow 3 x).const_mul (c 1)).div_const 3)).fun_add
      (((hasDerivAt_pow 5 x).const_mul (c 2)).div_const 5)).fun_add
      (((hasDerivAt_pow 7 x).const_mul (c 3)).div_const 7)).fun_add
      (((hasDerivAt_pow 9 x).const_mul (c 4)).div_const 9)).congr_deriv ?_
    simp only [quartic]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    (Continuous.intervalIntegrable (by unfold quartic; fun_prop) _ _)]
  ring

/-- Polynomial bounds for `ψ` on `[A, B]` integrate to bounds for its integral. -/
private theorem integral_profile_mem_Icc {c d : Fin 5 → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B)
    (hc : ∀ x, 0 < x → A ^ 2 < x ^ 2 → x ^ 2 ≤ B ^ 2 → quartic c 1 (x ^ 2) ≤ profile x)
    (hd : ∀ x, 0 < x → A ^ 2 < x ^ 2 → x ^ 2 ≤ B ^ 2 → profile x ≤ quartic d 1 (x ^ 2)) :
    ∫ x in A..B, profile x ∈
      Icc (∫ x in A..B, quartic c 1 (x ^ 2)) (∫ x in A..B, quartic d 1 (x ^ 2)) := by
  have hint (e : Fin 5 → ℝ) : IntervalIntegrable (fun x ↦ quartic e 1 (x ^ 2)) volume A B :=
    Continuous.intervalIntegrable (by unfold quartic; fun_prop) _ _
  have hprof : IntervalIntegrable profile volume A B :=
    (intervalIntegrable_profile hA).symm.trans (intervalIntegrable_profile (hA.trans hAB))
  constructor
  · refine intervalIntegral.integral_mono_on_of_le_Ioo hAB (hint c) hprof fun x hx ↦ ?_
    have hx0 := hA.trans_lt hx.1
    exact hc x hx0 (by gcongr; exact hx.1) (by gcongr; exact hx.2.le)
  · refine intervalIntegral.integral_mono_on_of_le_Ioo hAB hprof (hint d) fun x hx ↦ ?_
    have hx0 := hA.trans_lt hx.1
    exact hd x hx0 (by gcongr; exact hx.1) (by gcongr; exact hx.2.le)

/-! The three enclosures. Each goal left by `refine` is an inequality between homogeneous
polynomials in `u, v ≥ 0`; in the difference of its two sides all coefficients are nonnegative. -/

private theorem integral_profile_zero_two_mem_Icc :
    ∫ x in (0 : ℝ)..2, profile x ∈ Icc 1.0317787 1.0318268 := by
  have h := integral_profile_mem_Icc (A := 0) (B := 2)
    (c := ![0.577333, -0.057668, 0.006135, -0.000544, 0.00002773])
    (d := ![0.577357, -0.057668, 0.006135, -0.000544, 0.00002773])
    (by norm_num) (by norm_num) (fun _ ↦ quartic_le_profile (by norm_num) ?_)
    (fun _ ↦ profile_le_quartic (by norm_num) ?_ ?_)
  · rw [integral_quartic, integral_quartic] at h
    norm_num at h ⊢
    constructor <;> linarith
  all_goals
    intro u v hu hv
    rw [← sub_nonneg]
    simp only [sinhSqSum, quartic, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.factorial, Matrix.cons_val]
    ring_nf
    positivity

private theorem integral_profile_two_three_mem_Icc :
    ∫ x in (2 : ℝ)..3, profile x ∈ Icc 0.3653681 0.3653842 := by
  have h := integral_profile_mem_Icc (A := 2) (B := 3)
    (c := ![0.572085, -0.052806, 0.0043381, -0.00022763, 0.00000545])
    (d := ![0.572101, -0.052806, 0.0043381, -0.00022763, 0.00000545])
    (by norm_num) (by norm_num) (fun _ ↦ quartic_le_profile (by norm_num) ?_)
    (fun _ ↦ profile_le_quartic (by norm_num) ?_ ?_)
  · rw [integral_quartic, integral_quartic] at h
    norm_num at h ⊢
    constructor <;> linarith
  all_goals
    intro u v hu hv
    rw [← sub_nonneg]
    simp only [sinhSqSum, quartic, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.factorial, Matrix.cons_val]
    ring_nf
    positivity

private theorem integral_profile_three_four_mem_Icc :
    ∫ x in (3 : ℝ)..4, profile x ∈ Icc 0.2803809 0.2804010 := by
  have h := integral_profile_mem_Icc (A := 3) (B := 4)
    (c := ![0.545463, -0.041164, 0.0023858, -0.000078856, 0.000001109])
    (d := ![0.545483, -0.041164, 0.0023858, -0.000078856, 0.000001109])
    (by norm_num) (by norm_num) (fun _ ↦ quartic_le_profile (by norm_num) ?_)
    (fun _ ↦ profile_le_quartic (by norm_num) ?_ ?_)
  · rw [integral_quartic, integral_quartic] at h
    norm_num at h ⊢
    constructor <;> linarith
  all_goals
    intro u v hu hv
    rw [← sub_nonneg]
    simp only [sinhSqSum, quartic, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.factorial, Matrix.cons_val]
    ring_nf
    positivity

/-! ### The value of the constant -/

private theorem kacConstant_eq_profile : kacConstant = 2 / π * (-log 2 +
    ((∫ x in (0 : ℝ)..2, profile x) + (∫ x in (2 : ℝ)..3, profile x) +
      ∫ x in (3 : ℝ)..4, profile x) + ∫ x in Ioi 4, (profile x - 1 / x)) := by
  have hint {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) : IntervalIntegrable profile volume A B :=
    (intervalIntegrable_profile hA).symm.trans (intervalIntegrable_profile hB)
  rw [intervalIntegral.integral_add_adjacent_intervals (hint le_rfl zero_le_two)
      (hint zero_le_two zero_le_three),
    intervalIntegral.integral_add_adjacent_intervals (hint le_rfl zero_le_three)
      (hint zero_le_three zero_le_four), kacConstant_eq_integral_add_integral four_pos,
    show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
  simp only [profile]
  push_cast
  ring

/-- The constant `C₁` of Kac's asymptotics is greater than `0.6257`. -/
theorem kacConstant_gt_d4 : 0.6257 < kacConstant := by
  have h := integral_Ioi_four_profile_sub_mem_Icc.1
  have h1 := integral_profile_zero_two_mem_Icc.1
  have h2 := integral_profile_two_three_mem_Icc.1
  have h3 := integral_profile_three_four_mem_Icc.1
  rw [kacConstant_eq_profile, div_mul_eq_mul_div, lt_div_iff₀ pi_pos]
  linarith [pi_lt_d6, log_two_lt_d9, exp_neg_eight_mem_Ioo.2]

/-- The constant `C₁` of Kac's asymptotics is less than `0.6258`. -/
theorem kacConstant_lt_d4 : kacConstant < 0.6258 := by
  have h := integral_Ioi_four_profile_sub_mem_Icc.2
  have h1 := integral_profile_zero_two_mem_Icc.2
  have h2 := integral_profile_two_three_mem_Icc.2
  have h3 := integral_profile_three_four_mem_Icc.2
  rw [kacConstant_eq_profile, div_mul_eq_mul_div, div_lt_iff₀ pi_pos]
  linarith [pi_gt_d6, log_two_gt_d9, exp_neg_eight_mem_Ioo.1]

end TauCeti
