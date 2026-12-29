/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.NumberTheory.Divisors

/-!
# The divisor power sums and `ζ * ζ = σ 0`

* `ArithmeticFunction.zeta_mul_zeta`, `ArithmeticFunction.coe_zeta_mul_coe_zeta`: the Dirichlet
  square of `ζ` is the divisor-count function `σ 0`.
* `ArithmeticFunction.sigma_prime_pow_succ`: the recurrence `σ_j(p^{m+1}) = p^j σ_j(p^m) + 1`.
* `ArithmeticFunction.sigma_one_eq_sum_odd_divisors_add`: `σ(n)` is the sum of the odd divisors of
  `n` plus `2 σ(n / 2)` when `n` is even.
* `ArithmeticFunction.sigma_sub_pow_mul_sigma_div_mul_of_coprime`: for a prime `P`, the function
  `n ↦ σ_j(n) - P^j σ_j(n / P)` (the second term present only when `P ∣ n`) is multiplicative.
-/

public section

open Finset
open scoped ArithmeticFunction.sigma ArithmeticFunction.zeta

namespace ArithmeticFunction

/-- The Dirichlet square of `ζ` is the divisor-count function `σ 0`. -/
theorem zeta_mul_zeta : (ζ * ζ : ArithmeticFunction ℕ) = σ 0 :=
  pow_zero_eq_zeta ▸ zeta_mul_pow_eq_sigma

/-- The Dirichlet square of `ζ` in `ArithmeticFunction R` is `σ 0`. -/
theorem coe_zeta_mul_coe_zeta {R : Type*} [Semiring R] : (ζ * ζ : ArithmeticFunction R) = σ 0 := by
  rw [← natCoe_mul, zeta_mul_zeta]

/-- The prime-power recurrence for the divisor power sum: `σ_j(p^{m+1}) = p^j σ_j(p^m) + 1`. -/
theorem sigma_prime_pow_succ {j p : ℕ} (hp : p.Prime) (m : ℕ) :
    σ j (p ^ (m + 1)) = p ^ j * σ j (p ^ m) + 1 := by
  have hsum (n : ℕ) : σ j (p ^ n) = ∑ i ∈ range (n + 1), (p ^ j) ^ i := by
    rw [sigma_apply_prime_pow hp]
    exact sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm]
  rw [hsum, hsum]
  exact geom_sum_succ

/-- The divisor sum `σ(n)` splits into the sum of the odd divisors of `n` and the sum of the even
ones, which is `2 σ(n / 2)` when `n` is even and empty otherwise. -/
theorem sigma_one_eq_sum_odd_divisors_add (n : ℕ) :
    σ 1 n = (∑ d ∈ n.divisors with Odd d, d) + if 2 ∣ n then 2 * σ 1 (n / 2) else 0 := by
  have heven : (∑ d ∈ n.divisors with 2 ∣ d, d) = if 2 ∣ n then 2 * σ 1 (n / 2) else 0 := by
    split_ifs with h
    · rw [Nat.sum_divisors_filter_dvd h, sigma_one_apply, mul_sum]
    · exact sum_eq_zero fun d hd ↦ (h ((mem_filter.mp hd).2.trans
        (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1))).elim
  rw [← heven, sigma_one_apply, add_comm]
  simpa only [← even_iff_two_dvd, Nat.not_even_iff_odd] using
    (sum_filter_add_sum_filter_not n.divisors (fun d ↦ 2 ∣ d) (fun d ↦ d)).symm

/-- For a prime `P`, the function `n ↦ σ_j(n) - P^j σ_j(n / P)`, the second term present only when
`P ∣ n`, is multiplicative. For `j = 1` it is the eigenvalue of `T_n` on the weight-two
Eisenstein series of level `P`. -/
theorem sigma_sub_pow_mul_sigma_div_mul_of_coprime {j P a b : ℕ} (hP : P.Prime)
    (hab : a.Coprime b) :
    ((σ j (a * b) : ℤ) - if P ∣ a * b then (P : ℤ) ^ j * σ j (a * b / P) else 0) =
      ((σ j a : ℤ) - if P ∣ a then (P : ℤ) ^ j * σ j (a / P) else 0) *
        ((σ j b : ℤ) - if P ∣ b then (P : ℤ) ^ j * σ j (b / P) else 0) := by
  have hσ {m n : ℕ} (h : m.Coprime n) : (σ j (m * n) : ℤ) = σ j m * σ j n := by
    rw [isMultiplicative_sigma.map_mul_of_coprime h, Nat.cast_mul]
  by_cases ha : P ∣ a <;> by_cases hb : P ∣ b
  · exact absurd (Nat.dvd_one.1 ((Nat.dvd_gcd ha hb).trans hab.gcd_eq_one.dvd)) hP.ne_one
  · have hab' : P ∣ a * b := dvd_mul_of_dvd_left ha b
    simp only [ha, hb, hab', ↓reduceIte, sub_zero]
    rw [← Nat.div_mul_right_comm ha, hσ hab,
      hσ (Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd ha) hab)]
    ring
  · have hab' : P ∣ a * b := dvd_mul_of_dvd_right hb a
    simp only [ha, hb, hab', ↓reduceIte, sub_zero]
    rw [Nat.mul_div_assoc a hb, hσ hab,
      hσ (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hb) hab)]
    ring
  · have hab' : ¬ P ∣ a * b := hP.prime.not_dvd_mul ha hb
    simp only [ha, hb, hab', ↓reduceIte, sub_zero, hσ hab]

end ArithmeticFunction
