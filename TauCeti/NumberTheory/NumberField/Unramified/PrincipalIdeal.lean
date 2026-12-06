/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.Data.Nat.Squarefree
import TauCeti.NumberTheory.NumberField.PrimeIdeal

/-!
# Squarefree principal ideals at unramified primes

A squarefree rational integer supported on unramified primes generates a squarefree ideal in
the ring of integers. The factorization into distinct primes allows congruences modulo that
ideal to be imposed by reduction modulo its prime factors.
-/

public section

open Ideal IsDedekindDomain NumberField

namespace TauCeti

/-- A squarefree natural number supported on rational primes that are unramified in `K`
generates a squarefree ideal of `𝓞 K`. -/
theorem squarefree_span_natCast_of_unramified (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (hn : Squarefree n)
    (hun : ∀ p ∈ n.primeFactors, ∀ (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})],
      Algebra.IsUnramifiedAt (𝓞 ℚ) Q) :
    Squarefree (span {(n : 𝓞 K)}) := by
  classical
  have hprime (p : ℕ) (hp : p ∈ n.primeFactors) : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [← Nat.prod_primeFactors_of_squarefree hn,
    ← TauCeti.NumberField.prod_biUnion_primesOverFinset_eq_span_prod hprime hun]
  have hQ (Q : Ideal (𝓞 K))
      (hQ : Q ∈ n.primeFactors.biUnion (fun p ↦ primesOverFinset (span {(p : ℤ)}) (𝓞 K))) :
      Prime Q := by
    obtain ⟨p, hp, hQp, hOver⟩ :=
      (TauCeti.NumberField.mem_biUnion_primesOverFinset_iff hprime).mp hQ
    have hne : (span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      simpa using (hprime p hp).ne_zero
    exact prime_of_mem_primesOver hne ⟨hQp, hOver⟩
  exact Finset.squarefree_prod_of_pairwise_isCoprime
    (fun Q h Q' h' hne ↦ (hQ Q h).irreducible.isRelPrime_iff_not_dvd.mpr
      ((prime_dvd_prime_iff_eq (hQ Q h) (hQ Q' h')).not.mpr hne))
    (fun Q h ↦ (hQ Q h).squarefree)

end TauCeti
