/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Bernoulli
import TauCeti.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule.Strip

/-!
# Examples and counterexamples for trapezoidal error bounds

Two polynomials show why `TauCeti.abs_trapezoidal_error_le_of_odd_deriv_eq` requires
positive order and matching odd derivatives. For `TauCeti.norm_trapezoid_sub_integral_le_of_strip`,
the constant function with no nodes shows why the node count must be positive. With one node,
`exp (iz/2)` changes sign after `2π` and shows why `2π`-periodicity matters.
The strip bound also gives an explicit error estimate for `1 / (2 - cos z)`.
-/

open Set
open scoped Nat Real

namespace TauCeti

-- The second derivative is nonnegative, but the endpoint slopes differ.
example :
    let f := fun x : ℝ ↦ x ^ 4 / 12 - x ^ 5 / 10 + x ^ 6 / 30
    ContDiffOn ℝ 2 f (Icc 0 1) ∧
    iteratedDerivWithin 1 f (Icc 0 1) 0 = 0 ∧ iteratedDerivWithin 1 f (Icc 0 1) 1 = 1 / 30 ∧
    |trapezoidal_error f 1 0 1| = 1 / 280 ∧
    |(bernoulli 2 : ℝ)| / 2! * ((1 - 0) / 1) ^ 2 *
      (∫ x in (0 : ℝ)..1, |iteratedDerivWithin 2 f (Icc 0 1) x|) = 1 / 360 ∧
    (1 : ℝ) / 360 < 1 / 280 := by
  intro f
  have hd : deriv f = fun x ↦ x ^ 3 / 3 - x ^ 4 / 2 + x ^ 5 / 5 := by
    funext x
    simp (disch := fun_prop) only [f, deriv_fun_add, deriv_fun_sub, deriv_div_const,
      deriv_pow_field]
    ring
  have hd₂ : deriv (deriv f) = fun x ↦ x ^ 2 * (1 - x) ^ 2 := by
    rw [hd]
    funext x
    simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_div_const, deriv_pow_field]
    ring
  have hwithin (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin n f (Icc 0 1) x = iteratedDeriv n f x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (by unfold f; fun_prop) hx
  refine ⟨by unfold f; fun_prop, ?_, ?_, ?_, ?_, by norm_num⟩
  · rw [hwithin _ _ (left_mem_Icc.mpr zero_le_one), iteratedDeriv_one, hd]
    norm_num
  · rw [hwithin _ _ (right_mem_Icc.mpr zero_le_one), iteratedDeriv_one, hd]
    norm_num
  · rw [trapezoidal_error, trapezoidal_integral_one]
    unfold f
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub] <;>
      norm_num [intervalIntegral.integral_div, integral_pow]
  · have hint : (∫ x in (0 : ℝ)..1, |iteratedDerivWithin 2 f (Icc 0 1) x|) =
        deriv f 1 - deriv f 0 := by
      refine (intervalIntegral.integral_congr (g := fun x ↦ x ^ 2 * (1 - x) ^ 2) ?_).trans
        (intervalIntegral.integral_deriv_eq_sub' _ hd₂ (by rw [hd]; intros; fun_prop)
          (by fun_prop))
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      dsimp only
      rw [hwithin _ x hx, iteratedDeriv_succ, iteratedDeriv_one, hd₂, abs_of_nonneg (by positivity)]
    norm_num [hint, hd, bernoulli_two, Nat.factorial]

-- At order zero there are no matching conditions and the proposed bound is the L¹ norm.
example :
    let f := fun x : ℝ ↦ (1 - x) ^ 4
    ContDiffOn ℝ 0 f (Icc 0 1) ∧ |trapezoidal_error f 1 0 1| = 3 / 10 ∧
    |(bernoulli 0 : ℝ)| / 0! * ((1 - 0) / 1) ^ 0 *
      (∫ x in (0 : ℝ)..1, |iteratedDerivWithin 0 f (Icc 0 1) x|) = 1 / 5 ∧
    (1 : ℝ) / 5 < 3 / 10 := by
  intro f
  have hint : (∫ x in (0 : ℝ)..1, f x) = 1 / 5 := by
    rw [intervalIntegral.integral_comp_sub_left (fun x ↦ x ^ 4)]
    norm_num [integral_pow]
  have habs (x : ℝ) : |f x| = f x := abs_of_nonneg (by unfold f; positivity)
  refine ⟨by unfold f; fun_prop, ?_, ?_, by norm_num⟩
  · rw [trapezoidal_error, trapezoidal_integral_one, hint]
    norm_num [f]
  · norm_num [iteratedDerivWithin_zero, habs, hint, bernoulli_zero]

open _root_.Complex

-- With no nodes even the constant function has nonzero error and a zero bound.
example :
    let f := fun _ : ℂ ↦ (1 : ℂ)
    Differentiable ℂ f ∧ (∀ x : ℝ, f (x + 2 * π) = f x) ∧
    (∀ z : ℂ, |z.im| < 1 → ‖f z‖ ≤ 1) ∧
    periodicTrapezoid (fun x : ℝ ↦ f x) 0 = 0 ∧ (∫ x in (0 : ℝ)..2 * π, f x) = 2 * π ∧
    ‖periodicTrapezoid (fun x : ℝ ↦ f x) 0 - ∫ x in (0 : ℝ)..2 * π, f x‖ >
      4 * π * 1 / (Real.exp (1 * 0) - 1) := by
  intro f
  refine ⟨differentiable_const _, ?_⟩
  simp [f, intervalIntegral.integral_const, Complex.real_smul, Real.pi_pos]

-- The half-frequency exponential is entire but changes sign after one period of the rule.
example :
    let f := fun z : ℂ ↦ exp (I / 2 * z)
    Differentiable ℂ f ∧ (∀ z : ℂ, |z.im| < 10 → ‖f z‖ ≤ Real.exp 5) ∧
    f (0 + 2 * π) ≠ f 0 ∧
    ‖periodicTrapezoid (fun x : ℝ ↦ f x) 1 - ∫ x in (0 : ℝ)..2 * π, f x‖ =
      ‖(2 * π - 4 * I : ℂ)‖ ∧
    4 < ‖(2 * π - 4 * I : ℂ)‖ ∧
    4 * π * Real.exp 5 / (Real.exp (10 * 1) - 1) < 2384 / 21999 ∧ (2384 : ℝ) / 21999 < 1 := by
  intro f
  have hp : I / 2 * (2 * π) = π * I := by ring
  refine ⟨by unfold f; fun_prop, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · intro z hz
    unfold f
    rw [norm_exp, Real.exp_le_exp, div_mul_eq_mul_div, div_ofNat_re, I_mul_re]
    linarith [(abs_lt.mp hz).1]
  · norm_num [f, hp, exp_pi_mul_I]
  · have hint : (∫ x in (0 : ℝ)..2 * π, f x) = 4 * I := by
      unfold f
      rw [integral_exp_mul_complex (by simp : I / 2 ≠ 0)]
      simp only [ofReal_mul, ofReal_ofNat, hp, exp_pi_mul_I, ofReal_zero, mul_zero, exp_zero]
      rw [div_div_eq_mul_div, div_I]
      ring
    rw [hint]
    simp [f]
  · refine lt_of_lt_of_le ?_ (re_le_norm _)
    simp
    linarith [Real.pi_gt_three]
  · have he : 148 < Real.exp 5 := by
      suffices (148 : ℝ) < Real.exp 1 ^ 5 by simpa using this
      grw [← Real.exp_one_gt_d9]
      norm_num
    rw [mul_one, show (10 : ℝ) = 5 + 5 by norm_num, Real.exp_add]
    rw [div_lt_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith [mul_lt_mul_of_pos_right Real.pi_lt_four (Real.exp_pos 5)]

-- For `a > 0` with `cosh a < 2` the strip bound applies to `1 / (2 - cos z)`.
example {a : ℝ} (ha : 0 < a) (ha' : Real.cosh a < 2) {N : ℕ} (hN : 0 < N) :
    ‖periodicTrapezoid (fun x : ℝ ↦ 1 / (2 - Complex.cos x)) N -
      ∫ x in (0 : ℝ)..2 * π, 1 / (2 - Complex.cos x)‖ ≤
      4 * π * (1 / (2 - Real.cosh a)) / (Real.exp (a * N) - 1) := by
  simpa only [Complex.norm_two] using
    norm_trapezoid_sub_integral_one_div_sub_cos_le (c := 2) ha (by rwa [Complex.norm_two]) hN

end TauCeti
