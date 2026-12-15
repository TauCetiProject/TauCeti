/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.Choose.Central

/-!
# Wallis integrals of `cos` over `[0, π]`

Mathlib computes `∫₀^π sin x ^ n` as `integral_sin_pow_odd` and `integral_sin_pow_even`. This
file gives the cosine counterparts:

* `TauCeti.integral_cos_pow_odd`: `∫₀^π cos x ^ (2 m + 1) = 0`;
* `TauCeti.integral_cos_pow_even`: `∫₀^π cos x ^ (2 m) = π * C(2 m, m) / 4 ^ m`.

The even case is stated with the central binomial coefficient, which is the form the moments of
the Chebyshev weight `Polynomial.Chebyshev.measureT` need.
-/

public section

open Real intervalIntegral

namespace TauCeti

/-- The odd powers of `cos` integrate to zero over `[0, π]`. -/
theorem integral_cos_pow_odd (m : ℕ) : ∫ x in (0 : ℝ)..π, cos x ^ (2 * m + 1) = 0 := by
  simpa using integral_sin_pow_mul_cos_pow_odd (a := 0) (b := π) 0 m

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

end TauCeti
