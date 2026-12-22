/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Factors
public import Mathlib.GroupTheory.Submonoid.Centralizer

/-!
# Monoid homomorphisms out of the positive integers

By unique factorization, the multiplicative monoid `ℕ+` is the free commutative monoid on the
prime numbers. A monoid homomorphism from `ℕ+` to a monoid `M`, which need not be commutative, is
therefore the same as a family of pairwise commuting elements of `M` indexed by the primes.

## Main definitions

* `TauCeti.pnatPrimesLift`: the monoid homomorphism `ℕ+ →* M` with prescribed pairwise commuting
  values at the primes.

## Main results

* `MonoidHom.ext_pnat_prime`: monoid homomorphisms out of `ℕ+` that agree at the primes are equal.
-/

public section

/-- Monoid homomorphisms out of `ℕ+` that agree at the prime numbers are equal. -/
theorem MonoidHom.ext_pnat_prime {M : Type*} [MulOneClass M] {f g : ℕ+ →* M}
    (h : ∀ p : ℕ+, p.Prime → f p = g p) : f = g := by
  ext n
  induction n using PNat.strongInductionOn with
  | _ n ih =>
  rcases eq_or_ne n 1 with rfl | hn
  · simp
  obtain ⟨p, hp, m, rfl⟩ := PNat.exists_prime_and_dvd hn
  rw [map_mul, map_mul, h p hp, ih m (by simpa using hp.one_lt)]

namespace TauCeti

open scoped IsMulCommutative

variable {M : Type*} [Monoid M]

/-- The monoid homomorphism `ℕ+ →* M` with prescribed values `φ p` at the primes, for a family `φ`
of pairwise commuting elements of a monoid `M`. -/
noncomputable def pnatPrimesLift (φ : Nat.Primes → M) (hφ : ∀ p q, Commute (φ p) (φ q)) :
    ℕ+ →* M :=
  have : IsMulCommutative (Submonoid.closure (Set.range φ)) :=
    Submonoid.isMulCommutative_closure _ (by
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ _
      exact hφ p q)
  (Submonoid.closure (Set.range φ)).subtype.comp
    { toFun n := (Multiset.map
        (fun p ↦ (⟨φ p, Submonoid.subset_closure ⟨p, rfl⟩⟩ : Submonoid.closure (Set.range φ)))
        n.factorMultiset).prod
      map_one' := by rw [PNat.factorMultiset_one]; exact Multiset.prod_zero
      map_mul' m n := by
        rw [PNat.factorMultiset_mul]
        exact (congrArg _ (Multiset.map_add _ _ _)).trans (Multiset.prod_add _ _) }

@[simp]
theorem pnatPrimesLift_apply_prime (φ : Nat.Primes → M) (hφ : ∀ p q, Commute (φ p) (φ q))
    (p : Nat.Primes) : pnatPrimesLift φ hφ p = φ p := by
  simp [pnatPrimesLift, PNat.factorMultiset_ofPrime, PrimeMultiset.ofPrime]

end TauCeti
