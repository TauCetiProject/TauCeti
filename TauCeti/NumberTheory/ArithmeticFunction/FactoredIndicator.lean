/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# The indicator of the integers factored over a set of primes

For a set `S` of natural numbers, say that `n` is `S`-factored when `n ≠ 0` and every prime factor
of `n` lies in `S`; only the primes of `S` matter, and for finite `S` these are Mathlib's
`Nat.factoredNumbers S`. This file defines the indicator `1_{⟨S⟩}` of the `S`-factored numbers as
an arithmetic function, `ArithmeticFunction.factoredIndicator S`, which is the product
`∏_{p ∣ n} 1_S(p)` over the prime factors of `n` and hence multiplicative.

The main result describes the Möbius function restricted to the `S`-factored numbers as a
Dirichlet convolution: `μ · 1_{⟨S⟩} = 1_{⟨Sᶜ⟩} * μ`, that is,

  `1_{⟨S⟩}(n) μ(n) = ∑_{a b = n} 1_{⟨Sᶜ⟩}(a) μ(b)`,

where `a` runs over the integers all of whose prime factors lie outside `S`. Equivalently,
`∑_{d ∣ n, d ∈ ⟨S⟩} μ(d)` is `1` when no prime factor of `n` lies in `S` and `0` otherwise. For
`S = {p | ¬ p ∣ q}` the left side is `μ(n)` on the `n` coprime to `q` and `0` elsewhere, and `a`
runs over the divisors of the powers of `q`. Summing the convolution identity writes the
summatory functions of the Möbius function restricted to `⟨S⟩` through the unrestricted ones at
the arguments `x / a`, which is how explicit bounds for the coprime Möbius sums are deduced from
bounds for the full sums.

## Main declarations

* `ArithmeticFunction.factoredIndicator`: the indicator of the `S`-factored numbers.
* `ArithmeticFunction.factoredIndicator_apply`: its value, `1` at the `n ≠ 0` all of whose prime
  factors lie in `S` and `0` elsewhere.
* `ArithmeticFunction.factoredIndicator_apply_prime`: its value at a prime `p`, `1` when `p ∈ S`
  and `0` otherwise.
* `ArithmeticFunction.isMultiplicative_factoredIndicator`: it is multiplicative.
* `ArithmeticFunction.coe_moebius_pmul_factoredIndicator_apply`: `(μ · 1_{⟨S⟩})(n)` is `μ(n)` on
  the `S`-factored `n` and `0` elsewhere.
* `ArithmeticFunction.coe_moebius_pmul_factoredIndicator_mul_coe_zeta`:
  `(μ · 1_{⟨S⟩}) * ζ = 1_{⟨Sᶜ⟩}`.
* `ArithmeticFunction.coe_moebius_pmul_factoredIndicator`: `μ · 1_{⟨S⟩} = 1_{⟨Sᶜ⟩} * μ`.

## References

* O. Ramaré, *Explicit estimates on several summatory functions involving the Moebius function*,
  Math. Comp. 84 (2015), 1359–1387, the decomposition preceding Lemma 1.9.
-/

public section

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ArithmeticFunction

variable {R : Type*}

section CommMonoidWithZero

variable [CommMonoidWithZero R]

open Classical in
/-- The indicator `1_{⟨S⟩}` of the `S`-factored numbers as an arithmetic function: `1` at the
`n ≠ 0` all of whose prime factors lie in `S`, and `0` elsewhere. It is the product
`∏_{p ∣ n} 1_S(p)` over the prime factors of `n`. -/
noncomputable def factoredIndicator (S : Set ℕ) : ArithmeticFunction R :=
  prodPrimeFactors fun p ↦ if p ∈ S then 1 else 0

open Classical in
/-- `1_{⟨S⟩}(n)` is `1` when `n ≠ 0` and every prime factor of `n` lies in `S`, and `0`
otherwise. -/
theorem factoredIndicator_apply (S : Set ℕ) (n : ℕ) :
    factoredIndicator S n = if n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p ∈ S then (1 : R) else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [factoredIndicator, prodPrimeFactors_apply hn, prod_boole]
  simp [hn]

/-- `1_{⟨S⟩}(n) = 1` when `n ≠ 0` and every prime factor of `n` lies in `S`. -/
theorem factoredIndicator_apply_of_forall {S : Set ℕ} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, p ∈ S) : factoredIndicator S n = (1 : R) := by
  classical
  rw [factoredIndicator_apply, ite_eq_left_iff]
  exact fun h' ↦ absurd ⟨hn, h⟩ h'

/-- `1_{⟨S⟩}(n) = 0` when some prime factor of `n` lies outside `S`. -/
theorem factoredIndicator_apply_of_exists {S : Set ℕ} {n : ℕ}
    (h : ∃ p ∈ n.primeFactors, p ∉ S) : factoredIndicator S n = (0 : R) := by
  classical
  obtain ⟨p, hp, hpS⟩ := h
  rw [factoredIndicator_apply, ite_eq_right_iff]
  exact fun h' ↦ absurd (h'.2 p hp) hpS

open Classical in
/-- At a prime `p`, `1_{⟨S⟩}(p)` is `1` when `p ∈ S` and `0` otherwise. -/
@[simp]
theorem factoredIndicator_apply_prime (S : Set ℕ) {p : ℕ} (hp : p.Prime) :
    factoredIndicator S p = if p ∈ S then (1 : R) else 0 := by
  rw [factoredIndicator_apply, hp.primeFactors]
  simp [hp.ne_zero]

/-- The indicator of the `S`-factored numbers is multiplicative. -/
@[arith_mult]
theorem isMultiplicative_factoredIndicator (S : Set ℕ) :
    (factoredIndicator S : ArithmeticFunction R).IsMultiplicative :=
  IsMultiplicative.prodPrimeFactors _

end CommMonoidWithZero

section CommRing

variable [CommRing R]

open Classical in
/-- `(μ · 1_{⟨S⟩})(n)` is `μ(n)` when every prime factor of `n` lies in `S`, and `0` otherwise. -/
theorem coe_moebius_pmul_factoredIndicator_apply (S : Set ℕ) (n : ℕ) :
    (μ : ArithmeticFunction R).pmul (factoredIndicator S) n =
      if ∀ p ∈ n.primeFactors, p ∈ S then (μ n : R) else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [pmul_apply, intCoe_apply, factoredIndicator_apply]
  split_ifs <;> simp_all

/-- Summing the Möbius function over the `S`-factored divisors of `n` gives `1` when no prime
factor of `n` lies in `S`, and `0` otherwise: `(μ · 1_{⟨S⟩}) * ζ = 1_{⟨Sᶜ⟩}`. -/
theorem coe_moebius_pmul_factoredIndicator_mul_coe_zeta (S : Set ℕ) :
    (μ : ArithmeticFunction R).pmul (factoredIndicator S) * (ζ : ArithmeticFunction R) =
      factoredIndicator Sᶜ := by
  classical
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [coe_mul_zeta_apply, pmul_apply, intCoe_apply]
  rw [← (isMultiplicative_factoredIndicator S).prodPrimeFactors_one_sub _ hn]
  conv_rhs => rw [factoredIndicator, prodPrimeFactors_apply hn]
  refine prod_congr rfl fun p hp ↦ ?_
  have hp := Nat.prime_of_mem_primeFactors hp
  rw [factoredIndicator_apply_prime S hp]
  by_cases hpS : p ∈ S <;> simp [hpS]

/-- The Möbius function restricted to the `S`-factored numbers is a Dirichlet convolution of `μ`
with the indicator of the numbers all of whose prime factors lie outside `S`:
`μ · 1_{⟨S⟩} = 1_{⟨Sᶜ⟩} * μ`. -/
theorem coe_moebius_pmul_factoredIndicator (S : Set ℕ) :
    (μ : ArithmeticFunction R).pmul (factoredIndicator S) =
      (factoredIndicator Sᶜ : ArithmeticFunction R) * μ := by
  rw [← coe_moebius_pmul_factoredIndicator_mul_coe_zeta, mul_assoc, coe_zeta_mul_coe_moebius,
    mul_one]

end CommRing

end ArithmeticFunction
