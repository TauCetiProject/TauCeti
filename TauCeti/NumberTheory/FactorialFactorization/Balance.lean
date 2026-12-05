/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Prime.Factorial
import TauCeti.Data.Nat.Prime.Basic

/-!
# Prime-exponent balance for bounded factorial factorizations

`Nat.factorialFactorizationBalance` measures the signed difference of prime exponents using
`Nat.factorization`. For factors in `[1, n]`,
`Nat.prod_eq_factorial_iff_factorialFactorizationBalance_eq_zero` characterizes when their
product is `n!` by the vanishing of the balances at primes up to `n`.
`Nat.factorialFactorizationBalance_add` and `Nat.factorialFactorizationBalance_cons`
describe how adding factors changes the balance; `Nat.factorialFactorizationBalance_zero` and
`Nat.factorialFactorizationBalance_singleton` compute it for empty and singleton multisets.

## References

* A. Kontorovich, T. Tao and contributors, *Prime Number Theorem And* (PNT+),
  blueprint, §8.1, Definition 8.1.3 and Lemma 8.1.1: the balance and exactness steps
  of the waste-and-score framework.
  <https://alexkontorovich.github.io/PrimeNumberTheoremAnd/blueprint/tertiary-chapter.html>
-/

public section

namespace Nat

/-- The signed excess of the exponent of `p` in the product of `A` over its exponent in `n!`. -/
def factorialFactorizationBalance (n : ℕ) (A : Multiset ℕ) (p : ℕ) : ℤ :=
  (A.prod.factorization p : ℤ) - ((n !).factorization p : ℤ)

/-- The balance is the difference of the two exponents, taken in `ℤ`. -/
theorem factorialFactorizationBalance_eq_sub (n : ℕ) (A : Multiset ℕ) (p : ℕ) :
    factorialFactorizationBalance n A p =
      (A.prod.factorization p : ℤ) - ((n !).factorization p : ℤ) := by rfl

/-- The empty multiset has balance equal to the negative of the exponent of `p` in `n!`. -/
@[simp] theorem factorialFactorizationBalance_zero (n p : ℕ) :
    factorialFactorizationBalance n 0 p = -((n !).factorization p : ℤ) := by
  simp only [factorialFactorizationBalance_eq_sub, Multiset.prod_zero, factorization_one,
    Finsupp.zero_apply, Int.natCast_zero, zero_sub]

/-- The balance of `{a}` is the exponent of `p` in `a` minus its exponent in `n!`. -/
@[simp] theorem factorialFactorizationBalance_singleton (n a p : ℕ) :
    factorialFactorizationBalance n {a} p =
      (a.factorization p : ℤ) - ((n !).factorization p : ℤ) := by
  rw [factorialFactorizationBalance_eq_sub, Multiset.prod_singleton]

/-- The balance at `p` vanishes exactly when the two exponents of `p` agree. -/
@[simp] theorem factorialFactorizationBalance_eq_zero_iff (n : ℕ) (A : Multiset ℕ) (p : ℕ) :
    factorialFactorizationBalance n A p = 0 ↔ A.prod.factorization p = (n !).factorization p := by
  rw [factorialFactorizationBalance_eq_sub, sub_eq_zero, Int.natCast_inj]

/-- Adding a multiset of nonzero factors increases the balance by the exponent in its product,
provided the original product is nonzero. -/
theorem factorialFactorizationBalance_add (n p : ℕ) {A B : Multiset ℕ}
    (hA : A.prod ≠ 0) (hB : B.prod ≠ 0) :
    factorialFactorizationBalance n (A + B) p =
      factorialFactorizationBalance n A p + (B.prod.factorization p : ℤ) := by
  simp only [factorialFactorizationBalance_eq_sub, Multiset.prod_add, factorization_mul hA hB,
    Finsupp.add_apply, Int.natCast_add]
  omega

/-- Adjoining a nonzero factor increases the balance by its exponent at `p`, provided the
original product is nonzero. -/
@[simp] theorem factorialFactorizationBalance_cons (n p : ℕ) {a : ℕ} {A : Multiset ℕ}
    (ha : a ≠ 0) (hA : A.prod ≠ 0) :
    factorialFactorizationBalance n (a ::ₘ A) p =
      factorialFactorizationBalance n A p + (a.factorization p : ℤ) := by
  rw [← Multiset.singleton_add, add_comm]
  simpa only [Multiset.prod_singleton] using
    factorialFactorizationBalance_add n p (B := {a}) hA
      (by simpa only [Multiset.prod_singleton] using ha)

/-- A multiset of positive factors at most `n` has product `n!` exactly when its balance
vanishes at every prime at most `n`. The hypothesis `A.prod ≠ 0` excludes zero factors. -/
theorem prod_eq_factorial_iff_factorialFactorizationBalance_eq_zero {n : ℕ} {A : Multiset ℕ}
    (hprod : A.prod ≠ 0) (hbound : ∀ a ∈ A, a ≤ n) :
    A.prod = n ! ↔ ∀ p, p.Prime → p ≤ n → factorialFactorizationBalance n A p = 0 := by
  constructor
  · intro h p _ _
    rw [factorialFactorizationBalance_eq_zero_iff, h]
  · intro hbalance
    apply eq_of_factorization_eq hprod (factorial_ne_zero n)
    intro p
    by_cases hp : p.Prime
    · by_cases hpn : p ≤ n
      · exact (factorialFactorizationBalance_eq_zero_iff n A p).mp (hbalance p hp hpn)
      · have hA : ¬p ∣ A.prod :=
          fun hdvd ↦ hpn (hp.le_of_dvd_multiset_prod_of_forall_dvd_le hprod
            (fun a ha _ ↦ hbound a ha) hdvd)
        have hn : ¬p ∣ n ! := fun hdvd ↦ hpn (hp.dvd_factorial.mp hdvd)
        rw [factorization_eq_zero_of_not_dvd hA, factorization_eq_zero_of_not_dvd hn]
    · rw [factorization_eq_zero_of_not_prime _ hp, factorization_eq_zero_of_not_prime _ hp]

end Nat
