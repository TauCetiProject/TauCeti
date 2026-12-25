/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Transformed
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The higher-order equation for cylinder functions

For a solution `C` of Bessel's equation of integer order `n ≥ 1`, the function
`w(z) = z^(n/2) C(2λ√z)` satisfies `z^n w⁽²ⁿ⁾ = (−1)^n λ^(2n) w`. Rotating the scale
`λ` by any `2n`-th root of unity gives solutions of the same equation (DLMF 10.13.8).

The square-root substitution in `Complex.cpow_mul_comp_mul_cpow_ode_of_bessel_ode`
gives the reduced equation `z w′′ + (1 − n) w′ = −λ² w`. Differentiation lowers the
parameter `n` by one, so induction gives the higher-order equation without choosing a
basis of cylinder functions.

## References

* NIST Digital Library of Mathematical Functions, [10.13.5](https://dlmf.nist.gov/10.13.E5)
  and [10.13.8](https://dlmf.nist.gov/10.13.E8).
-/

public section

open Filter Topology
open scoped Real

/-- An analytic solution of the reduced Bessel equation `z w′′ + (1 − n) w′ = a w`
satisfies `z^n w⁽²ⁿ⁾ = a^n w`. This form also holds at the singular point `z = 0`. -/
theorem AnalyticAt.pow_mul_iteratedDeriv_eq_of_reduced_bessel_ode
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {w : 𝕜 → 𝕜} {a z : 𝕜}
    (hw : AnalyticAt 𝕜 w z) (n : ℕ)
    (hode : ∀ᶠ y in 𝓝 z, y * deriv (deriv w) y + (1 - n : 𝕜) * deriv w y = a * w y) :
    z ^ n * iteratedDeriv (2 * n) w z = a ^ n * w z := by
  induction n generalizing w z with
  | zero => simp
  | succ n ih =>
    -- The derivative solves the equation with parameter n.
    have hshift : ∀ᶠ y in 𝓝 z,
        y * deriv (deriv (deriv w)) y + (1 - n : 𝕜) * deriv (deriv w) y = a * deriv w y := by
      filter_upwards [hw.eventually_analyticAt, hode.eventually_nhds] with y hy he
      have hd := (((hasDerivAt_id' y).mul hy.deriv.deriv.differentiableAt.hasDerivAt).add
        (hy.deriv.differentiableAt.hasDerivAt.const_mul (1 - ((n + 1 : ℕ) : 𝕜)))).unique
        ((hy.differentiableAt.hasDerivAt.const_mul a).congr_of_eventuallyEq he)
      push_cast at hd
      linear_combination hd
    have hrec : ∀ᶠ y in 𝓝 z,
        y ^ n * iteratedDeriv (2 * n) (deriv w) y = a ^ n * deriv w y := by
      filter_upwards [hw.eventually_analyticAt, hshift.eventually_nhds] with y hy he
      exact ih hy.deriv he
    -- Multiply by y before differentiating to avoid a negative power when n = 0.
    have hg : AnalyticAt 𝕜 (iteratedDeriv (2 * n) (deriv w)) z := by
      rw [iteratedDeriv_eq_iterate]
      exact hw.deriv.iterated_deriv _
    have hr := (hasDerivAt_id' z).mul (hw.deriv.differentiableAt.hasDerivAt.const_mul (a ^ n))
    have hd := ((hasDerivAt_pow (n + 1) z).mul hg.differentiableAt.hasDerivAt).unique
      (hr.congr_of_eventuallyEq
        (hrec.mono fun y hy => by simp only [Pi.mul_apply, pow_succ', mul_assoc, ← hy]))
    have he := hode.self_of_nhds
    simp only [Nat.cast_succ, Nat.add_sub_cancel] at hd he
    rw [Nat.mul_succ, iteratedDeriv_succ, iteratedDeriv_succ']
    linear_combination hd - (n + 1 : 𝕜) * hrec.self_of_nhds + a ^ n * he

namespace Complex

variable {U : Set ℂ} {C : ℂ → ℂ} {z : ℂ}

/-- Let `C` be a holomorphic solution of Bessel's equation of order `n` on an open set `U`.
On the principal branch, the `2n`-th derivative of `w(z) = z^(n/2) C(2λ√z)` is
`(−1)^n λ^(2n) z^(−n) w(z)` at each `z` in the slit plane with `2λ√z ∈ U`. -/
theorem iteratedDeriv_cpow_mul_comp_mul_cpow_one_half_of_bessel_ode
    (hU : IsOpen U) (hC : DifferentiableOn ℂ C U) (n : ℕ)
    (hode : ∀ u ∈ U, u ^ 2 * deriv (deriv C) u + u * deriv C u + (u ^ 2 - (n : ℂ) ^ 2) * C u = 0)
    (l : ℂ) (hz : z ∈ slitPlane) (hl : 2 * l * z ^ (1 / 2 : ℂ) ∈ U) :
    iteratedDeriv (2 * n) (fun y => y ^ ((n : ℂ) / 2) * C (2 * l * y ^ (1 / 2 : ℂ))) z =
      (-1 : ℂ) ^ n * l ^ (2 * n) * (z ^ n)⁻¹ *
        (z ^ ((n : ℂ) / 2) * C (2 * l * z ^ (1 / 2 : ℂ))) := by
  have hg : AnalyticAt ℂ (fun y => 2 * l * y ^ (1 / 2 : ℂ)) z :=
    analyticAt_const.mul (analyticAt_id.cpow analyticAt_const hz)
  have hw : AnalyticAt ℂ (fun y => y ^ ((n : ℂ) / 2) * C (2 * l * y ^ (1 / 2 : ℂ))) z :=
    (analyticAt_id.cpow analyticAt_const hz).mul
      ((hC.analyticOnNhd hU _ hl).fun_comp_of_eq hg rfl)
  have h := hw.pow_mul_iteratedDeriv_eq_of_reduced_bessel_ode (a := -(l ^ 2)) n (by
    filter_upwards [isOpen_slitPlane.eventually_mem hz,
      hg.continuousAt.eventually_mem (hU.mem_nhds hl)] with y hy hly
    have he := cpow_mul_comp_mul_cpow_ode_of_bessel_ode hU hC hode
      (n / 2) (1 / 2) (2 * l) hy hly
    rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num, cpow_one] at he
    apply mul_left_cancel₀ (slitPlane_ne_zero hy)
    linear_combination he)
  rw [neg_pow, ← pow_mul] at h
  rw [mul_right_comm _ (z ^ n)⁻¹, ← h, mul_comm _ (z ^ n)⁻¹,
    inv_mul_cancel_left₀ (pow_ne_zero n (slitPlane_ne_zero hz))]

/-- **DLMF 10.13.8**. For each integer `k`, the function
`w(z) = z^(n/2) C(2λ exp(kπi/n) √z)` satisfies `w⁽²ⁿ⁾ = (−1)^n λ^(2n) z^(−n) w`
wherever `z` lies in the slit plane and the argument of `C` lies in its domain. -/
theorem iteratedDeriv_cpow_mul_comp_mul_exp_mul_cpow_one_half_of_bessel_ode
    (hU : IsOpen U) (hC : DifferentiableOn ℂ C U) (n : ℕ)
    (hode : ∀ u ∈ U, u ^ 2 * deriv (deriv C) u + u * deriv C u + (u ^ 2 - (n : ℂ) ^ 2) * C u = 0)
    (l : ℂ) (k : ℤ) (hz : z ∈ slitPlane)
    (hl : 2 * l * exp (k * π * I / n) * z ^ (1 / 2 : ℂ) ∈ U) :
    iteratedDeriv (2 * n) (fun y => y ^ ((n : ℂ) / 2) *
      C (2 * l * exp (k * π * I / n) * y ^ (1 / 2 : ℂ))) z =
      (-1 : ℂ) ^ n * l ^ (2 * n) * (z ^ n)⁻¹ *
        (z ^ ((n : ℂ) / 2) * C (2 * l * exp (k * π * I / n) * z ^ (1 / 2 : ℂ))) := by
  have hrot : exp (k * π * I / n) ^ (2 * n) = 1 := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [← exp_natCast_mul, show ((2 * n : ℕ) : ℂ) * (k * π * I / n) = k * (2 * π * I) by
      push_cast
      field_simp, exp_int_mul_two_pi_mul_I]
  have h := iteratedDeriv_cpow_mul_comp_mul_cpow_one_half_of_bessel_ode
    hU hC n hode (l * exp (k * π * I / n)) hz (by rwa [← mul_assoc])
  simpa only [← mul_assoc 2 l, mul_pow, hrot, mul_one] using h

end Complex
