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

/-- **The orbits of primes above `S` are the primes of `S`.** For a Galois extension `L/K`,
sending a prime of `𝓞 L` above `S` to the prime of `𝓞 K` below it identifies the orbits of
`Aut(L/K)` on the primes above `S` with `S`: the primes above `S` are the disjoint union of the
primes over each `v ∈ S`, and those form a single nonempty orbit. -/
noncomputable def orbitRelQuotientPrimesAboveEquiv [IsGalois K L] :
    orbitRel.Quotient (L ≃ₐ[K] L) (primesAbove (𝓞 K) (𝓞 L) S) ≃ S :=
  letI (v : S) : Unique (orbitRel.Quotient (L ≃ₐ[K] L) (v.val.asIdeal.primesOver (𝓞 L))) :=
    ((pretransitive_iff_unique_quotient_of_nonempty _ _).1 inferInstance).some
  (MulAction.orbitRelQuotientCongr (MulEquiv.refl _)
      (sigmaPrimesOverEquivPrimesAbove (𝓞 K) (𝓞 L) S).symm fun σ w ↦
        (Equiv.symm_apply_eq _).2 (by
          rw [sigmaPrimesOverEquivPrimesAbove_smul, Equiv.apply_symm_apply]; rfl)).trans
    (MulAction.orbitRelQuotientSigmaEquiv.trans (Equiv.sigmaUnique S _))

/-- The orbit of a prime above `S` corresponds to the prime of `S` below it. -/
@[simp]
theorem coe_orbitRelQuotientPrimesAboveEquiv_mk [IsGalois K L] (w : primesAbove (𝓞 K) (𝓞 L) S) :
    (orbitRelQuotientPrimesAboveEquiv K L S (Quotient.mk'' w) : HeightOneSpectrum (𝓞 K)) =
      w.val.under (𝓞 K) := by
  rw [orbitRelQuotientPrimesAboveEquiv, Equiv.trans_apply, MulAction.orbitRelQuotientCongr_mk,
    Equiv.trans_apply, MulAction.orbitRelQuotientSigmaEquiv_mk]
  exact sigmaPrimesOverEquivPrimesAbove_symm_apply_fst _ _ S w

/-- A prime above `S` lies in the orbit corresponding to `v ∈ S` exactly when it lies over `v`. -/
@[simp]
theorem mem_orbit_orbitRelQuotientPrimesAboveEquiv_symm_iff [IsGalois K L] (v : S)
    (w : primesAbove (𝓞 K) (𝓞 L) S) :
    w ∈ ((orbitRelQuotientPrimesAboveEquiv K L S).symm v).orbit ↔ w.val.under (𝓞 K) = v := by
  rw [orbitRel.Quotient.mem_orbit, Equiv.eq_symm_apply, Subtype.ext_iff,
    coe_orbitRelQuotientPrimesAboveEquiv_mk]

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
