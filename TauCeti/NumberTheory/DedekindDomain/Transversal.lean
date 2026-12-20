/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic
import TauCeti.RingTheory.DedekindDomain.ConjugateFactorization
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Conjugate-transversal ideal families in a Dedekind domain

Let `σ` be a ring automorphism of a Dedekind domain `R` and `S` a finite set of nonzero prime
ideals, packaged as `IsDedekindDomain.HeightOneSpectrum R`, on which `σ` acts as a
fixed-point-free involution. Pairing each prime with its conjugate `σ p ≠ p`, the product of
one prime from each pair gives many ideals `A`, each satisfying
`A * σ A = ∏ p ∈ S, p.asIdeal`.

`TauCeti.DedekindDomain.exists_transversal_family` is the `Finset` lower-bound form of
`TauCeti.ncard_setOf_mul_map_eq_prod` (in
`TauCeti.RingTheory.DedekindDomain.ConjugateFactorization`), which counts these ideals
exactly (`2 ^ (S.card / 2)`). Readers needing the exact count or the full set of such
ideals should use `TauCeti.ncard_setOf_mul_map_eq_prod` directly.

## Main results

* `TauCeti.DedekindDomain.exists_transversal_family`: the family of
  `≥ 2 ^ (S.card / 2)` ideals.

## Provenance

Migrated from
[kim-em/erdos-unit-distance](https://github.com/kim-em/erdos-unit-distance), the formalization
of L. Alpöge's disproof of the uniform-constant Erdős unit-distance conjecture, where it counted
the conjugate-product ideals over primes `p ≡ 1 (mod 4)` in a concrete CM field.
-/

public section

namespace TauCeti.DedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

include R

/-- **Conjugate-transversal ideal family.** For a fixed-point-free involution `σ` of a finite set
`S` of height-one primes of a Dedekind domain, there are at least `2 ^ (S.card / 2)` ideals `A`
with `A * σ A = ∏ p ∈ S, p.asIdeal`. -/
theorem exists_transversal_family (σ : R ≃+* R) (S : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (hinv : ∀ p ∈ S, IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv σ p ∈ S) (hinvol : ∀ p ∈ S,
      IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv σ
        (IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv σ p) = p)
    (hfree : ∀ p ∈ S, IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv σ p ≠ p) :
    ∃ G : Finset (Ideal R), 2 ^ (S.card / 2) ≤ G.card ∧
      ∀ A ∈ G, A * Ideal.map (σ : R →+* R) A = ∏ p ∈ S, p.asIdeal := by
  classical
  have hinj : Set.InjOn IsDedekindDomain.HeightOneSpectrum.asIdeal
      (S : Set (IsDedekindDomain.HeightOneSpectrum R)) :=
    fun p _ q _ h ↦ IsDedekindDomain.HeightOneSpectrum.ext h
  have hmap (p : IsDedekindDomain.HeightOneSpectrum R) : Ideal.map (σ : R →+* R) p.asIdeal =
      (IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv σ p).asIdeal :=
    (IsDedekindDomain.HeightOneSpectrum.asIdeal_equivOfRingEquiv σ p).symm
  have hn := TauCeti.ncard_setOf_mul_map_eq_prod (σ := (σ : R →+* R))
    (S := S.image IsDedekindDomain.HeightOneSpectrum.asIdeal)
    (by simp only [Finset.mem_image]; rintro _ ⟨p, -, rfl⟩; exact p.isPrime)
    (by simp only [Finset.mem_image]; rintro _ ⟨p, -, rfl⟩; exact p.ne_bot)
    (by simp only [Finset.mem_image]; rintro _ ⟨p, hp, rfl⟩; exact ⟨_, hinv p hp, (hmap p).symm⟩)
    (by simp only [Finset.mem_image]; rintro _ ⟨p, hp, rfl⟩; rw [hmap, hmap, hinvol p hp])
    (by
      simp only [Finset.mem_image]
      rintro _ ⟨p, hp, rfl⟩ h
      exact hfree p hp (IsDedekindDomain.HeightOneSpectrum.ext (by rw [← hmap]; exact h)))
  rw [Finset.prod_image hinj, Finset.card_image_of_injOn hinj] at hn
  have hfin : {A : Ideal R | A * Ideal.map (σ : R →+* R) A = ∏ p ∈ S, p.asIdeal}.Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hn]; positivity)
  exact ⟨hfin.toFinset, by rw [← Set.ncard_eq_toFinset_card _ hfin, hn],
    fun A hA ↦ hfin.mem_toFinset.1 hA⟩

end TauCeti.DedekindDomain
