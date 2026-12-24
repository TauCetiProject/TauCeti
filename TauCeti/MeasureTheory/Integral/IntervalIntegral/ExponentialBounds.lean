/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrating exponential decay away from the ends of an interval

A function on `[a, b]` whose norm decays exponentially with the distance to the endpoints, like
`A * exp (-(κ * (t - a))) + B * exp (-(κ * (b - t)))`, has an integral of norm at most
`(A + B) / κ`, whatever the length of the interval
(`TauCeti.intervalIntegral.norm_integral_le_of_norm_le_exp_add_exp`). This is the continuous-time
counterpart of summing two geometric series. It bounds, for example, the integral of the difference
of two orbits of a hyperbolic flow that follow each other for a long time.
-/

public section

open MeasureTheory Set

namespace TauCeti.intervalIntegral

/-- The integral over `[a, b]` of the exponential decay away from the left endpoint. -/
theorem integral_exp_neg_mul_sub_left {κ : ℝ} (hκ : κ ≠ 0) (a b : ℝ) :
    ∫ t in a..b, Real.exp (-(κ * (t - a))) = (1 - Real.exp (-(κ * (b - a)))) / κ := by
  have h := intervalIntegral.integral_comp_mul_sub (a := a) (b := b) Real.exp
    (neg_ne_zero.2 hκ) (-κ * a)
  rw [integral_exp, sub_self, Real.exp_zero, smul_eq_mul] at h
  rw [show (fun t ↦ Real.exp (-(κ * (t - a)))) = fun t ↦ Real.exp (-κ * t - -κ * a) by
    funext t; ring_nf, h, show -κ * b - -κ * a = -(κ * (b - a)) by ring]
  field_simp
  ring

/-- The integral over `[a, b]` of the exponential decay away from the right endpoint. -/
theorem integral_exp_neg_mul_sub_right {κ : ℝ} (hκ : κ ≠ 0) (a b : ℝ) :
    ∫ t in a..b, Real.exp (-(κ * (b - t))) = (1 - Real.exp (-(κ * (b - a)))) / κ := by
  -- reflect the interval about its midpoint
  have h := intervalIntegral.integral_comp_sub_left (a := a) (b := b)
    (fun t ↦ Real.exp (-(κ * (t - a)))) (a + b)
  rw [add_sub_cancel_right, add_sub_cancel_left, integral_exp_neg_mul_sub_left hκ] at h
  simpa only [sub_right_comm (a + b) _ a, add_sub_cancel_left] using h

/-- A function on `[a, b]` whose norm is at most
`A * exp (-(κ * (t - a))) + B * exp (-(κ * (b - t)))` has an integral of norm at most
`(A + B) / κ`, independently of the length of the interval. -/
theorem norm_integral_le_of_norm_le_exp_add_exp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a b A B κ : ℝ} (hab : a ≤ b) (hκ : 0 < κ) (hAB : 0 ≤ A + B)
    (h : ∀ t ∈ Ioc a b,
      ‖f t‖ ≤ A * Real.exp (-(κ * (t - a))) + B * Real.exp (-(κ * (b - t)))) :
    ‖∫ t in a..b, f t‖ ≤ (A + B) / κ := by
  have hA : Continuous fun t ↦ A * Real.exp (-(κ * (t - a))) := by fun_prop
  have hB : Continuous fun t ↦ B * Real.exp (-(κ * (b - t))) := by fun_prop
  refine (intervalIntegral.norm_integral_le_of_norm_le hab (.of_forall h)
    ((hA.add hB).intervalIntegrable _ _)).trans ?_
  rw [intervalIntegral.integral_add (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_neg_mul_sub_left hκ.ne', integral_exp_neg_mul_sub_right hκ.ne', ← add_mul,
    div_eq_mul_one_div (A + B)]
  gcongr
  exact sub_le_self _ (Real.exp_nonneg _)

end TauCeti.intervalIntegral
