/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
public import TauCeti.RepresentationTheory.OfMulAction.CharTwist

/-!
# Galois orbits of the primes above a set of primes

Let `L/K` be an extension of number fields and `S` a set of nonzero primes of `𝓞 K`. The group
`Aut(L/K)` permutes the primes of `𝓞 L` above `S`
(`TauCeti.primesAboveRingOfIntegersMulAction`). This file records the two facts about this action
that turn statements about orbits, such as the rank of a permutation module, into statements about
the primes of `S`:

* the action does not move the prime of `𝓞 K` below a prime, and the stabilizer of a prime above
  `S` is the stabilizer of its underlying ideal, its decomposition group;
* when `L/K` is Galois, the action is transitive on the primes above each `v ∈ S`, and every `v`
  has a prime above it, so the orbits are exactly the primes of `S`.

For a faithful character `χ` of `Aut(L/K)`, an orbit has its stabilizers in `ker χ` exactly when
they are trivial, that is, when the prime below splits completely in `L`. So the orbits indexing
the `χ`-eigenvectors of the permutation module on the primes above `S`
(`TauCeti.charTrivialOrbits`) are the completely split primes of `S`.

## Main results

* `TauCeti.under_smul_primesAbove_ringOfIntegers`: automorphisms preserve the prime below.
* `TauCeti.stabilizer_primesAbove_ringOfIntegers`: stabilizers are decomposition groups.
* `TauCeti.exists_smul_eq_of_under_eq_primesAbove`: for a Galois extension, primes above `S` over
  the same prime of `𝓞 K` are conjugate.
* `TauCeti.orbitRelQuotientPrimesAboveEquiv`: for a Galois extension, the orbits of primes above
  `S` correspond to the primes of `S`, by taking the prime below.
* `TauCeti.charTrivialOrbitsPrimesAboveEquiv`: for a Galois extension and a faithful character
  `χ`, the orbits whose stabilizers lie in `ker χ` correspond to the primes of `S` that split
  completely in `L`.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField MulAction Module
open scoped NumberField Pointwise

namespace TauCeti

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  (S : Set (HeightOneSpectrum (𝓞 K)))

/-- An automorphism of `L/K` does not change the prime of `𝓞 K` below a prime above `S`. -/
@[simp]
theorem under_smul_primesAbove_ringOfIntegers (σ : L ≃ₐ[K] L) (w : primesAbove (𝓞 K) (𝓞 L) S) :
    (σ • w).val.under (𝓞 K) = w.val.under (𝓞 K) := by
  apply asIdeal_injective
  rw [under_asIdeal, under_asIdeal, asIdeal_smul_primesAbove_ringOfIntegers, Ideal.under_smul]

/-- A prime above `S` has the same stabilizer in `Aut(L/K)` as its underlying ideal: its
decomposition group. -/
@[simp]
theorem stabilizer_primesAbove_ringOfIntegers (w : primesAbove (𝓞 K) (𝓞 L) S) :
    stabilizer (L ≃ₐ[K] L) w = stabilizer (L ≃ₐ[K] L) w.val.asIdeal := by
  ext σ
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← asIdeal_smul_primesAbove_ringOfIntegers,
    Subtype.ext_iff, HeightOneSpectrum.ext_iff]

/-- In a Galois extension, two primes above `S` lying over the same prime of `𝓞 K` differ by an
automorphism of `L/K`. -/
theorem exists_smul_eq_of_under_eq_primesAbove [IsGalois K L] {w w' : primesAbove (𝓞 K) (𝓞 L) S}
    (h : w.val.under (𝓞 K) = w'.val.under (𝓞 K)) : ∃ σ : L ≃ₐ[K] L, σ • w = w' := by
  have : w'.val.asIdeal.LiesOver (w.val.under (𝓞 K)).asIdeal := h ▸ inferInstance
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (w.val.under (𝓞 K)).asIdeal
    w.val.asIdeal w'.val.asIdeal (L ≃ₐ[K] L)
  exact ⟨σ, by rw [Subtype.ext_iff, HeightOneSpectrum.ext_iff,
    asIdeal_smul_primesAbove_ringOfIntegers, hσ]⟩

/-- **The orbits of primes above `S` are the primes of `S`.** For a Galois extension `L/K`,
sending a prime of `𝓞 L` above `S` to the prime of `𝓞 K` below it identifies the orbits of
`Aut(L/K)` on the primes above `S` with `S`: the prime below is constant on orbits, every prime of
`S` has a prime above it, and the primes above a fixed prime form a single orbit. -/
noncomputable def orbitRelQuotientPrimesAboveEquiv [IsGalois K L] :
    orbitRel.Quotient (L ≃ₐ[K] L) (primesAbove (𝓞 K) (𝓞 L) S) ≃ S :=
  Equiv.ofBijective
    (Quotient.lift (fun w ↦ ⟨w.val.under (𝓞 K), (mem_primesAbove_iff _ _ S _).1 w.prop⟩)
      fun w w' h ↦ by
        obtain ⟨σ, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 h)
        exact Subtype.ext (under_smul_primesAbove_ringOfIntegers K L S σ w'))
    ⟨fun ω ω' h ↦ by
      obtain ⟨w, rfl⟩ := Quotient.mk''_surjective ω
      obtain ⟨w', rfl⟩ := Quotient.mk''_surjective ω'
      -- `Quotient.lift` sends the orbits of `w` and `w'` to the primes below them.
      obtain ⟨σ, hσ⟩ := exists_smul_eq_of_under_eq_primesAbove K L S (congrArg Subtype.val h)
      exact Quotient.sound' (orbitRel_apply.2 (mem_orbit_iff.2 ⟨σ⁻¹, inv_smul_eq_iff.2 hσ.symm⟩)),
    fun v ↦ by
      obtain ⟨w, hw⟩ := under_surjective (𝓞 K) (𝓞 L) v.val
      exact ⟨Quotient.mk'' ⟨w, by simp [hw]⟩, Subtype.ext hw⟩⟩

/-- The orbit of a prime above `S` corresponds to the prime of `S` below it. -/
@[simp]
theorem coe_orbitRelQuotientPrimesAboveEquiv_mk [IsGalois K L] (w : primesAbove (𝓞 K) (𝓞 L) S) :
    (orbitRelQuotientPrimesAboveEquiv K L S (Quotient.mk'' w) : HeightOneSpectrum (𝓞 K)) =
      w.val.under (𝓞 K) :=
  (rfl)

section Character

variable {R : Type*} [CommRing R]

/-- **The orbits seen by a faithful character are the completely split primes.** Let `L/K` be a
Galois extension and `χ : Aut(L/K) →* Rˣ` an injective character. Taking the prime of `𝓞 K` below
identifies the orbits of primes of `L` above `S` all of whose stabilizers lie in `ker χ` with the
primes `v ∈ S` that split completely in `L`, i.e. have `[L : K]` primes above them. -/
noncomputable def charTrivialOrbitsPrimesAboveEquiv [IsGalois K L]
    (χ : (L ≃ₐ[K] L) →* Rˣ) (hχ : Function.Injective χ) :
    charTrivialOrbits (primesAbove (𝓞 K) (𝓞 L) S) χ ≃
      {v : S // (v.val.asIdeal.primesOver (𝓞 L)).ncard = finrank K L} :=
  (orbitRelQuotientPrimesAboveEquiv K L S).subtypeEquiv fun ω ↦ by
    obtain ⟨w, rfl⟩ := Quotient.mk''_surjective ω
    -- The kernel of `χ` is trivial, and the stabilizer of `w` is its decomposition group.
    rw [mk_mem_charTrivialOrbits_iff, (MonoidHom.ker_eq_bot_iff χ).2 hχ, le_bot_iff,
      stabilizer_primesAbove_ringOfIntegers, coe_orbitRelQuotientPrimesAboveEquiv_mk,
      ncard_primesOver_eq_finrank_iff_stabilizer_eq_bot K L _ w.val.asIdeal]

/-- The completely split prime attached to an orbit is the prime of `S` below its members. -/
@[simp]
theorem coe_charTrivialOrbitsPrimesAboveEquiv_apply [IsGalois K L]
    (χ : (L ≃ₐ[K] L) →* Rˣ) (hχ : Function.Injective χ)
    (ω : charTrivialOrbits (primesAbove (𝓞 K) (𝓞 L) S) χ) :
    (charTrivialOrbitsPrimesAboveEquiv K L S χ hχ ω : S) =
      orbitRelQuotientPrimesAboveEquiv K L S ω.val :=
  (rfl)

end Character

end TauCeti
