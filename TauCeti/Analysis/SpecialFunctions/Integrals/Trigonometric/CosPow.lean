/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Wallis integrals over `[0, π]`

Mathlib computes `∫₀^π sin x ^ n` as `integral_sin_pow_odd` and `integral_sin_pow_even`. This
file gives the cosine counterparts, the moments of `cos` against a power of `sin`, and the closed
form of `∫₀^π sin x ^ m` by the Gamma function, for both parities of `m` at once:

* `TauCeti.integral_cos_pow_odd`: `∫₀^π cos x ^ (2 m + 1) = 0`;
* `TauCeti.integral_cos_pow_even`: `∫₀^π cos x ^ (2 m) = π * C(2 m, m) / 4 ^ m`;
* `TauCeti.integral_cos_pow_odd_mul_sin_pow`: `∫₀^π cos x ^ (2 j + 1) * sin x ^ m = 0`;
* `TauCeti.integral_cos_pow_even_mul_sin_pow_succ`: the reduction of
  `∫₀^π cos x ^ (2 j + 2) * sin x ^ m` to `∫₀^π cos x ^ (2 j) * sin x ^ m`;
* `TauCeti.integral_sin_pow_mul_Gamma`:
  `(∫₀^π sin x ^ m) * Γ((m + 2) / 2) = √π * Γ((m + 1) / 2)`.

The integral of `cos x ^ (2 m)` is stated with the central binomial coefficient, which is the form
the moments of the Chebyshev weight `Polynomial.Chebyshev.measureT` need.
-/

public section

open Real intervalIntegral

namespace TauCeti

/-- The odd cosine moments of `sin ^ m` over `[0, π]` vanish:
`∫₀^π cos θ ^ (2 j + 1) * sin θ ^ m = 0`. -/
theorem integral_cos_pow_odd_mul_sin_pow (m j : ℕ) :
    ∫ θ in (0 : ℝ)..π, cos θ ^ (2 * j + 1) * sin θ ^ m = 0 := by
  simp_rw [mul_comm (cos _ ^ _)]
  rw [integral_sin_pow_mul_cos_pow_odd, sin_zero, sin_pi, integral_same]

/-- The odd powers of `cos` integrate to zero over `[0, π]`. -/
theorem integral_cos_pow_odd (m : ℕ) : ∫ x in (0 : ℝ)..π, cos x ^ (2 * m + 1) = 0 := by
  simpa using integral_cos_pow_odd_mul_sin_pow 0 m

/-- The Wallis integrals of `cos` over `[0, π]`: `∫₀^π cos x ^ (2 m) = π * C(2 m, m) / 4 ^ m`. -/
theorem integral_cos_pow_even (m : ℕ) :
    ∫ x in (0 : ℝ)..π, cos x ^ (2 * m) = π * Nat.centralBinom m / 4 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, integral_cos_pow, ih]
    simp only [sin_pi, sin_zero, mul_zero, sub_self, zero_div, zero_add]
    have hc : (Nat.centralBinom (m + 1) : ℝ) = 2 * (2 * m + 1) * Nat.centralBinom m / (m + 1) := by
      rw [eq_div_iff (by positivity), mul_comm]
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    rw [hc, pow_succ]
    push_cast
    field_simp
    ring

/-- The reduction formula for the even cosine moments of `sin ^ m` over `[0, π]`: with
`I j = ∫₀^π cos θ ^ (2 j) * sin θ ^ m`, one has `(m + 2 j + 2) * I (j + 1) = (2 j + 1) * I j`. -/
theorem integral_cos_pow_even_mul_sin_pow_succ (m j : ℕ) :
    ((m : ℝ) + 2 * j + 2) * ∫ θ in (0 : ℝ)..π, cos θ ^ (2 * (j + 1)) * sin θ ^ m =
      (2 * j + 1) * ∫ θ in (0 : ℝ)..π, cos θ ^ (2 * j) * sin θ ^ m := by
  have hderiv (θ : ℝ) : HasDerivAt (fun θ ↦ cos θ ^ (2 * j + 1) * sin θ ^ (m + 1))
      ((m + 1) * (cos θ ^ (2 * (j + 1)) * sin θ ^ m) -
        (2 * j + 1) * (cos θ ^ (2 * j) * sin θ ^ m - cos θ ^ (2 * (j + 1)) * sin θ ^ m)) θ := by
    convert ((hasDerivAt_cos θ).pow (2 * j + 1)).mul ((hasDerivAt_sin θ).pow (m + 1)) using 1
    have h := sin_sq_add_cos_sq θ
    push_cast
    simp only [Pi.pow_apply, pow_succ, pow_mul]
    linear_combination (2 * (j : ℝ) + 1) * (cos θ ^ 2) ^ j * sin θ ^ m * h
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π)
    (fun θ _ ↦ hderiv θ) (by apply Continuous.intervalIntegrable; fun_prop)
  simp only [sin_zero, sin_pi, zero_pow (Nat.succ_ne_zero m), mul_zero, sub_zero] at hint
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub] at hint
  · linear_combination hint
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- The Gamma closed form `∫₀^π sin θ ^ m = √π Γ((m + 1) / 2) / Γ((m + 2) / 2)`, stated without
division. -/
theorem integral_sin_pow_mul_Gamma (m : ℕ) :
    (∫ θ in (0 : ℝ)..π, sin θ ^ m) * Gamma (((m : ℝ) + 2) / 2) =
      √π * Gamma (((m : ℝ) + 1) / 2) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    norm_num [Gamma_one_half_eq, Real.mul_self_sqrt pi_pos.le]
  | one =>
    rw [show (((1 : ℕ) : ℝ) + 2) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_one_half_eq]
    norm_num [integral_sin]
    ring
  | more m ih _ =>
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    rw [integral_sin_pow, sin_zero, sin_pi, show (((m + 2 : ℕ) : ℝ) + 2) / 2 =
      ((m : ℝ) + 2) / 2 + 1 by push_cast; ring, show (((m + 2 : ℕ) : ℝ) + 1) / 2 =
      ((m : ℝ) + 1) / 2 + 1 by push_cast; ring, Gamma_add_one (by positivity),
      Gamma_add_one (by positivity)]
    simp only [zero_pow (Nat.succ_ne_zero m), zero_mul, sub_zero, zero_div, zero_add]
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    rw [mul_left_comm √π, ← ih]
    field_simp

end TauCeti
