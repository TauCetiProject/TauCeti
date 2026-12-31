/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.Module
public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.Tame.Basic

import TauCeti.Algebra.Ring.Units
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter

/-!
# Tame generator families and the removal of ramification

Let `E` be a number field, `E^alg = AlgebraicClosure E` and `G_E = Gal(E^alg/E)`. A **tame
generator family** for a prime `ℓ` and `ν ≥ 0` (`TauCeti.GaloisRep.IsTameGeneratorFamily`)
consists of finite places `w j` of `E` not above `ℓ`, a tame generator `τ j` of inertia at some
place of `E^alg` above `w j`, and elements `φ j` of `G_E` with `cyc(φ j) ≡ 1 mod ℓ^ν`, that is
fixing the roots of unity of order `ℓ^ν`.

At `φ j`, and at the inverses of its conjugates by the ring automorphisms of `E^alg` preserving `E`,
every power of the cyclotomic character is `≡ 1 mod ℓ^ν`.

For a CM field `E`, let `c` be a ring automorphism of `E^alg` restricting to complex conjugation
and `g^c = c g c⁻¹`. Let `V` be killed by a power of `ℓ`, with `G_E` acting through a homomorphism
`ρ`. By tame detection at one place and at the conjugate place
(`TauCeti.GaloisRep.apply_eq_zero_of_mem_inertiaAbove_of_isTameGeneratorAt`,
`TauCeti.GaloisRep.apply_eq_zero_of_mem_inertiaAbove_conjPlace_of_isTameGeneratorAt`), a cocycle
of the Selmer module unramified outside `S` and the places `w j`, `conj (w j)` is unramified
outside `S` as soon as it vanishes at `τ j` whenever `w j ∉ S` and at `(τ j ^ c)⁻¹` whenever
`conj (w j) ∉ S`, and the inertia above these places acts trivially on `V`.

## Main definitions

* `TauCeti.GaloisRep.IsTameGeneratorFamily`: a tame generator family.

## Main results

* `TauCeti.GaloisRep.IsTameGeneratorFamily.mem_cocycleSelmerModule_of_apply_eq_zero`: **killing
  tame generators removes ramification.**
* `TauCeti.GaloisRep.IsTameGeneratorFamily.pow_dvd_cyclotomicCharacter_pow_sub_one`,
  `TauCeti.GaloisRep.IsTameGeneratorFamily.pow_dvd_cyclotomicCharacter_algAutCongr_inv_pow_sub_one`:
  every power of the cyclotomic character is `≡ 1 mod ℓ^ν` at `φ j` and at `(c (φ j) c⁻¹)⁻¹`, for a
  ring automorphism `c` of `E^alg` restricting to an automorphism of `E`.

## Provenance

Adapted from the folder `grh` of leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache
2.0, descended from https://github.com/lsernau/grh-lean), file
`src/New/Congruences/FirstOrder/EvenClasses.lean` (`New.Selmer.IsTameGeneratorFamily`,
`New.Selmer.withConjInv`,
`New.Selmer.IsTameGeneratorFamily.cyclotomicInv_withConjInv_eq_one_and_dvd`, of which the
statements at `φ j` and `(φ j ^ c)⁻¹` are ported, and
`New.Selmer.IsTameGeneratorFamily.mem_selmerModule_of_tame_eq_zero`).
The places `w j` are height-one primes of `𝓞 E` here, the tame generators are
`ValuationSubring.IsTameGeneratorAt`, and the family is stated without `withConjInv`, the
conjugate inverses being written out where they are used; the statement at `(φ j ^ c)⁻¹` is for any
automorphism of `E` in place of complex conjugation. There the vanishing at the tame
generators and at their conjugate inverses is assumed at all indices; here it is assumed only
where the place is outside `S`.
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField groupCohomology
open scoped Pointwise

namespace TauCeti.GaloisRep

section Family

variable {E : Type} [Field E] [NumberField E] {J : Type*}

variable (ℓ : ℕ) [Fact ℓ.Prime] in
/-- A **tame generator family** for the prime `ℓ` and `ν ≥ 0`: finite places `w j` of `E` not above
`ℓ`, a tame generator `τ j` of inertia at some place of `E^alg` above `w j`, and elements `φ j` of
`G_E` whose `ℓ`-adic cyclotomic character is `≡ 1 mod ℓ^ν`, that is which fix the roots of unity
of order `ℓ^ν`. -/
structure IsTameGeneratorFamily (ν : ℕ) (w : J → HeightOneSpectrum (𝓞 E))
    (τ φ : J → AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) : Prop where
  /-- No `w j` lies above `ℓ`. -/
  natCast_notMem (j : J) : (ℓ : 𝓞 E) ∉ (w j).asIdeal
  /-- The cyclotomic character of `φ j` is `≡ 1 mod ℓ^ν`. -/
  pow_dvd_cyclotomicCharacter_sub_one (j : J) :
    (ℓ : ℤ_[ℓ]) ^ ν ∣ (cyclotomicCharacter (AlgebraicClosure E) ℓ (φ j).toRingEquiv : ℤ_[ℓ]) - 1
  /-- `τ j` is a tame generator of inertia at a place above `w j`. -/
  exists_isTameGeneratorAt (j : J) : ∃ A : ValuationSubring (AlgebraicClosure E),
    A.IsCenteredAt (w j).asIdeal ∧ A.IsTameGeneratorAt (w j) (τ j)

variable {ℓ : ℕ} [Fact ℓ.Prime] {ν : ℕ} {w : J → HeightOneSpectrum (𝓞 E)}
  {τ φ : J → AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E}

/-- In a tame generator family, every power of the cyclotomic character is `≡ 1 mod ℓ^ν` at the
elements `φ j`. -/
theorem IsTameGeneratorFamily.pow_dvd_cyclotomicCharacter_pow_sub_one
    (hw : IsTameGeneratorFamily ℓ ν w τ φ) (j : J) (e : ℕ) :
    (ℓ : ℤ_[ℓ]) ^ ν ∣
      ((cyclotomicCharacter (AlgebraicClosure E) ℓ (φ j).toRingEquiv ^ e : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) -
        1 := by
  rw [Units.val_pow_eq_pow_val]
  exact (hw.pow_dvd_cyclotomicCharacter_sub_one j).trans (sub_one_dvd_pow_sub_one _ e)

/-- In a tame generator family, no `w j` contains a power of `ℓ`. -/
theorem IsTameGeneratorFamily.natCast_pow_notMem (hw : IsTameGeneratorFamily ℓ ν w τ φ) (j : J)
    (e : ℕ) : ((ℓ ^ e : ℕ) : 𝓞 E) ∉ (w j).asIdeal := fun h ↦
  hw.natCast_notMem j ((w j).isPrime.mem_of_pow_mem e (by simpa using h))

/-- In a tame generator family, every power of the cyclotomic character is also `≡ 1 mod ℓ^ν` at
the elements `(c (φ j) c⁻¹)⁻¹`, for a ring automorphism `c` of `E^alg` restricting to an
automorphism `σ` of `E`: the cyclotomic character is invariant under conjugation by `c`. For a CM
field `E` and `σ` its complex conjugation, these are the conjugate inverses `(φ j ^ c)⁻¹`. -/
theorem IsTameGeneratorFamily.pow_dvd_cyclotomicCharacter_algAutCongr_inv_pow_sub_one
    {σ : E ≃+* E} {c : AlgebraicClosure E ≃+* AlgebraicClosure E}
    (hc : ∀ x, c (algebraMap E (AlgebraicClosure E) x) = algebraMap E (AlgebraicClosure E) (σ x))
    (hw : IsTameGeneratorFamily ℓ ν w τ φ) (j : J) (e : ℕ) :
    (ℓ : ℤ_[ℓ]) ^ ν ∣
      ((cyclotomicCharacter (AlgebraicClosure E) ℓ
          (σ.algAutCongr c hc (φ j))⁻¹.toRingEquiv ^ e : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1 := by
  -- the inverse in `G_E` is the inverse of ring automorphisms
  have htoRing (g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) :
      g⁻¹.toRingEquiv = g.toRingEquiv⁻¹ := RingEquiv.ext fun x ↦ by simp
  -- so `cyc((c φ c⁻¹)⁻¹) = cyc(φ)⁻¹`, as `cyc` is a character invariant under conjugation by `c`
  have hinv : cyclotomicCharacter (AlgebraicClosure E) ℓ
      (σ.algAutCongr c hc (φ j))⁻¹.toRingEquiv =
        (cyclotomicCharacter (AlgebraicClosure E) ℓ (φ j).toRingEquiv)⁻¹ := by
    rw [htoRing, map_inv, TauCeti.cyclotomicCharacter_algAutCongr ℓ σ c hc (φ j)]
  rw [hinv, Units.val_pow_eq_pow_val]
  exact (Units.dvd_val_inv_sub_one_iff.mpr (hw.pow_dvd_cyclotomicCharacter_sub_one j)).trans
    (sub_one_dvd_pow_sub_one _ e)

end Family

section Selmer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {J : Type*} {ℓ : ℕ} [Fact ℓ.Prime]
  {ν : ℕ} {w : J → HeightOneSpectrum (𝓞 E)} {τ φ : J → AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E}
  {O Λ V : Type*} [CommSemiring O] [Semiring Λ] [Algebra O Λ] [AddCommGroup V] [Module Λ V]
  [Module O V] [IsScalarTower O Λ V] {ρ : (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) →* Λ}
  {z : (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) → V}
  {c : AlgebraicClosure E ≃+* AlgebraicClosure E}
  (hc : ∀ x, c (algebraMap E (AlgebraicClosure E) x) =
    algebraMap E (AlgebraicClosure E) (complexConj E x))

/-- **Killing tame generators removes ramification.** Let `(w, τ, φ)` be a tame generator family
for `ℓ` over a CM field `E`, `c` a ring automorphism of `E^alg` restricting to complex conjugation,
and `V` killed by a power of `ℓ`, with `G_E` acting through `ρ` and the inertia above each `w j`
and `conj (w j)` outside `S` acting trivially. Let `z` be a member of the Selmer module of
cocycles unramified outside `T ⊆ S ∪ {w j} ∪ {conj (w j)}` with relations `L`. If `z (τ j) = 0`
whenever `w j ∉ S` and `z ((τ j ^ c)⁻¹) = 0` whenever `conj (w j) ∉ S`, then `z` is unramified
outside `S`. -/
theorem IsTameGeneratorFamily.mem_cocycleSelmerModule_of_apply_eq_zero
    (hw : IsTameGeneratorFamily ℓ ν w τ φ) {e : ℕ} (hV : ∀ x : V, ℓ ^ e • x = 0)
    {S T : Set (HeightOneSpectrum (𝓞 E))}
    {L : Set ((AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) →₀ Λ)}
    (hT : T ⊆ S ∪ Set.range w ∪ HeightOneSpectrum.conjPlace '' Set.range w)
    (hρ : ∀ j, ∀ g ∈ inertiaAbove E (AlgebraicClosure E) ({w j, (w j).conjPlace} \ S),
      ∀ x : V, ρ g • x = x)
    (hz : z ∈ cocycleSelmerModule O V ρ (inertiaAbove E (AlgebraicClosure E) Tᶜ) L)
    (hτ : ∀ j, w j ∉ S → z (τ j) = 0)
    (hτc : ∀ j, (w j).conjPlace ∉ S →
      z ((complexConj E).toRingEquiv.algAutCongr c hc (τ j))⁻¹ = 0) :
    z ∈ cocycleSelmerModule O V ρ (inertiaAbove E (AlgebraicClosure E) Sᶜ) L := by
  obtain ⟨hlc, hcoc, hX, hL⟩ := mem_cocycleSelmerModule_iff.mp hz
  refine mem_cocycleSelmerModule_iff.mpr ⟨hlc, hcoc, fun g hg ↦ ?_, hL⟩
  obtain ⟨v, hv, A, hA, hgA⟩ := mem_inertiaAbove_iff.mp hg
  have hgv : g ∈ inertiaAbove E (AlgebraicClosure E) {v} :=
    map_inertiaSubgroup_subset_inertiaAbove (Set.mem_singleton v) hA hgA
  by_cases hvT : v ∈ T
  · -- the new places: `v` is some `w j` or some `conj (w j)` outside `S`
    rcases hT hvT with (hvS | ⟨j, rfl⟩) | ⟨_, ⟨j, rfl⟩, rfl⟩
    · exact absurd hvS hv
    · obtain ⟨A₀, hA₀, hγ⟩ := hw.exists_isTameGeneratorAt j
      exact apply_eq_zero_of_mem_inertiaAbove_of_isTameGeneratorAt (hw.natCast_pow_notMem j e)
        (by simpa using hV)
        (fun g hg ↦ hρ j g (inertiaAbove_mono (show {w j} ⊆ {w j, (w j).conjPlace} \ S from
          Set.singleton_subset_iff.mpr ⟨Set.mem_insert _ _, hv⟩) hg))
        hlc hcoc hA₀ hγ (hτ j hv) hgv
    · obtain ⟨A₀, hA₀, hγ⟩ := hw.exists_isTameGeneratorAt j
      exact apply_eq_zero_of_mem_inertiaAbove_conjPlace_of_isTameGeneratorAt hc
        (hw.natCast_pow_notMem j e) (by simpa using hV)
        (fun g hg ↦ hρ j g (inertiaAbove_mono (show {(w j).conjPlace} ⊆ {w j, (w j).conjPlace} \ S
          from Set.singleton_subset_iff.mpr ⟨Set.mem_insert_of_mem _ rfl, hv⟩) hg))
        hlc hcoc hA₀ hγ (hτc j hv) hgv
  · -- the old places
    exact hX g (map_inertiaSubgroup_subset_inertiaAbove (T := Tᶜ) hvT hA hgA)

end Selmer

end TauCeti.GaloisRep
