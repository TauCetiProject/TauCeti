/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Exponent vectors indexed by the enumeration of the primes

Mathlib's `Nat.factorizationEquiv` identifies the positive natural numbers with the finitely
supported functions `ℕ →₀ ℕ` supported on the primes. Reindexing along the increasing enumeration
`Nat.nth Nat.Prime` of the primes identifies those with all finitely supported functions
`ℕ →₀ ℕ`: an exponent vector `a` corresponds to the function with value `a j` at the `j`-th prime.

## Main definitions

* `Nat.mapDomainNthPrimeEquiv`: the equivalence between `ℕ →₀ ℕ` and the finitely supported
  functions supported on the primes, `a ↦ a.mapDomain (Nat.nth Nat.Prime)`.
-/

public section

namespace Nat

/-- Reindexing along the increasing enumeration of the primes identifies the exponent vectors
`ℕ →₀ ℕ` with the finitely supported functions supported on primes. -/
noncomputable def mapDomainNthPrimeEquiv :
    (ℕ →₀ ℕ) ≃ {f : ℕ →₀ ℕ // ∀ q ∈ f.support, q.Prime} where
  toFun a := ⟨a.mapDomain (Nat.nth Nat.Prime), fun q hq ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq)
    exact Nat.prime_nth_prime j⟩
  invFun f := f.val.comapDomain (Nat.nth Nat.Prime)
    (Nat.nth_injective Nat.infinite_setOfPred_prime).injOn
  left_inv a := Finsupp.comapDomain_mapDomain _
    (Nat.nth_injective Nat.infinite_setOfPred_prime) a
  right_inv f := Subtype.ext <| Finsupp.mapDomain_comapDomain _
    (Nat.nth_injective Nat.infinite_setOfPred_prime) _ fun q hq ↦
      ⟨Nat.count Nat.Prime q, Nat.nth_count (f.property q hq)⟩

/-- The function attached to an exponent vector `a` is `a` reindexed by the enumeration of the
primes. -/
@[simp]
theorem coe_mapDomainNthPrimeEquiv (a : ℕ →₀ ℕ) :
    (mapDomainNthPrimeEquiv a : ℕ →₀ ℕ) = a.mapDomain (Nat.nth Nat.Prime) :=
  (rfl)

/-- The exponent vector of a function supported on the primes is its pullback along the
enumeration of the primes. -/
@[simp]
theorem mapDomainNthPrimeEquiv_symm_apply (f : {f : ℕ →₀ ℕ // ∀ q ∈ f.support, q.Prime}) :
    mapDomainNthPrimeEquiv.symm f = f.val.comapDomain (Nat.nth Nat.Prime)
      (Nat.nth_injective Nat.infinite_setOfPred_prime).injOn :=
  (rfl)

/-- The exponent vector with a single `1` at index `0` corresponds to the function with a single
`1` at the prime `2`. -/
example : (mapDomainNthPrimeEquiv (Finsupp.single 0 1) : ℕ →₀ ℕ) = Finsupp.single 2 1 := by
  rw [coe_mapDomainNthPrimeEquiv, Finsupp.mapDomain_single, Nat.nth_prime_zero_eq_two]

end Nat
