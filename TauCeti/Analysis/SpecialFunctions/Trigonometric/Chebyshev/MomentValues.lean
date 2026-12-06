/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.Choose.Central

/-!
# The moments of the Chebyshev weight

The Chebyshev weight `Polynomial.Chebyshev.measureT` is `dx / √(1 - x²)` on `(-1, 1)`. Under
`x = cos θ` its integrals become integrals over `[0, π]`, so its moments are the Wallis integrals
of `cos`.

## Main statements

* `Polynomial.Chebyshev.integral_pow_measureT`: for every `k`, `∫ x ^ k ∂measureT` is
  `π * C(k, k / 2) / 2 ^ k` for even `k` and `0` for odd `k`.

## References

* Szegő, *Orthogonal Polynomials*, Chapter 4 (Chebyshev polynomials of the first kind).
-/

public section

open MeasureTheory Real intervalIntegral

namespace Polynomial.Chebyshev

/-- The odd powers of `cos` integrate to zero over `[0, π]`, by the symmetry `θ ↦ π - θ`. -/
private theorem integral_cos_pow_odd_zero_pi (m : ℕ) :
    ∫ θ in (0 : ℝ)..π, Real.cos θ ^ (2 * m + 1) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (fun θ => Real.cos θ ^ (2 * m + 1))
    (a := 0) (b := π) π
  simp only [sub_self, sub_zero, Real.cos_pi_sub, neg_pow, Odd.neg_one_pow (odd_two_mul_add_one m),
    neg_one_mul, intervalIntegral.integral_neg] at h
  linarith

/-- The Wallis integrals of `cos` over `[0, π]`:
`∫₀^π cos θ ^ (2 m) = π * C(2 m, m) / 4 ^ m`. -/
private theorem integral_cos_pow_even_pi (m : ℕ) :
    ∫ θ in (0 : ℝ)..π, Real.cos θ ^ (2 * m) = π * (Nat.centralBinom m) / 4 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := integral_cos_pow (a := 0) (b := π) (n := 2 * m)
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, h, ih]
    simp only [Real.sin_pi, Real.sin_zero, mul_zero, sub_self, zero_div, zero_add]
    have hc : ((m + 1 : ℕ) : ℝ) * (Nat.centralBinom (m + 1) : ℝ) =
        2 * (2 * m + 1) * (Nat.centralBinom m : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    push_cast at hc ⊢
    rw [pow_succ]
    field_simp
    nlinarith [hc]

/-- **The moments of the Chebyshev weight.** For every `k`, `∫ x ^ k ∂measureT` is
`π * C(k, k / 2) / 2 ^ k` for even `k` and `0` for odd `k`. -/
theorem integral_pow_measureT (k : ℕ) :
    ∫ x, x ^ k ∂measureT =
      if Even k then π * (k.choose (k / 2)) / 2 ^ k else 0 := by
  rw [integral_measureT_eq_integral_cos (f := fun x => x ^ k)]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · simp only [even_two_mul, ↓reduceIte]
    rw [integral_cos_pow_even_pi, Nat.mul_div_cancel_left _ (by norm_num),
      ← Nat.centralBinom_eq_two_mul_choose, pow_mul]
    norm_num
  · simp only [Nat.not_even_two_mul_add_one, ↓reduceIte]
    exact integral_cos_pow_odd_zero_pi m

end Polynomial.Chebyshev
