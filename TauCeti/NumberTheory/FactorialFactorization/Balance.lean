/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Defs
public import TauCeti.NumberTheory.FactorialFactorization.Basic
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Prime-exponent balance for bounded factorial factorizations

Alongside the bounded-factor framework in `TauCeti.NumberTheory.FactorialFactorization.Basic`,
`Nat.factorialFactorizationBalance` measures the signed difference of prime exponents using
`Nat.factorization`. If all balances at primes up to `n` vanish, a multiset of factors in
`[1, n]` has product `n!`.
-/

public section

namespace Nat

/-- The signed excess of the exponent of `p` in the product of `A` over its exponent in `n!`. -/
def factorialFactorizationBalance (n : ℕ) (A : Multiset ℕ) (p : ℕ) : ℤ :=
  (A.prod.factorization p : ℤ) - ((n !).factorization p : ℤ)

/-- The balance is the difference of the two exponents, taken in `ℤ`. -/
@[simp] theorem factorialFactorizationBalance_apply (n : ℕ) (A : Multiset ℕ) (p : ℕ) :
    factorialFactorizationBalance n A p =
      (A.prod.factorization p : ℤ) - ((n !).factorization p : ℤ) := by rfl

/-- A multiset of positive factors at most `n` has product `n!` if its balance vanishes at every
prime at most `n`. Positivity is expressed by the equivalent condition that `A.prod ≠ 0`. -/
theorem prod_eq_factorial_of_factorialFactorizationBalance_eq_zero {n : ℕ} {A : Multiset ℕ}
    (hprod : A.prod ≠ 0) (hbound : ∀ a ∈ A, a ≤ n)
    (hbalance : ∀ p, p.Prime → p ≤ n → factorialFactorizationBalance n A p = 0) :
    A.prod = n ! := by
  apply factorization_inj hprod (factorial_ne_zero n)
  ext p
  by_cases hp : p.Prime
  · by_cases hpn : p ≤ n
    · simpa only [factorialFactorizationBalance_apply, sub_eq_zero, Int.ofNat_inj] using
        hbalance p hp hpn
    · have hA : ¬p ∣ A.prod := by
        intro hdvd
        exact hpn (le_of_prime_dvd_prod_of_forall_mem_le hp hprod hbound hdvd)
      have hn : ¬p ∣ n ! := fun hdvd ↦ hpn (hp.dvd_factorial.mp hdvd)
      rw [factorization_eq_zero_of_not_dvd hA, factorization_eq_zero_of_not_dvd hn]
  · rw [factorization_eq_zero_of_not_prime _ hp, factorization_eq_zero_of_not_prime _ hp]

end Nat
