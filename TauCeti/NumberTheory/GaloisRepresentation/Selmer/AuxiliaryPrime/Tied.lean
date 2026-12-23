/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.AuxiliaryPrime
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.TieDefect

/-!
# Tied primes and new auxiliary primes

Let `E` be a CM field, `G_E = Gal(Eᵃˡᵍ/E)`, `ℓ` a prime, `N ≥ 0` and `c` an endomorphism of `G_E`
(conjugation by a complex conjugation in the application). The descent for the Selmer groups of
the anticyclotomic twists of a family of Selmer data adds auxiliary primes one at a time. The primes
chosen so far form a **set of tied primes** (`TauCeti.GaloisRep.IsTiedPrimes`): a finite auxiliary
set `J` of places with a first prime `P₀ ∈ J`, where each `v ∈ J` carries auxiliary prime data
`(Q v, φ v, γ v, χ v)` for `q = ℓ ^ N` relative to the places above `ℓ`
(`TauCeti.GaloisRep.IsAuxPrimeData`) and slopes `s v i` in a ring `O`, one for each index `i` of the
family, subject to:

* for `v ≠ P₀` in `J`, `χ P₀ (φ v)` is `1 ∈ ℤ/ℓ^N` and `χ w (φ v)` is `0` for the other `w ∈ J`;
* `φ P₀ ∈ W` for a given set `W` and `s P₀ = 0`;
* no place of `S₀` and no `v ∈ J` other than `P₀` contains the norm of `P₀`;
* where `s v i ≠ 0`, the condition `U i` holds at `φ v` and at `(c (φ v))⁻¹`.

A **new auxiliary prime** for the index `i` (`TauCeti.GaloisRep.IsNewAuxiliaryPrime`) is a prime `P`
of prime norm, outside `J ∪ S₀` together with its conjugate and not containing the norm of `P₀`,
with auxiliary prime data `(Q', φ', γ', χ')` relative to every set of places inside
`(J ∖ {P₀}) ∪ {w ∣ ℓ}`, such that `χ' φ' = 0`, `χ v φ'` is `1` for `v = P₀` and `0` for the other
`v ∈ J`, and `U i` holds at `φ'` and `(c φ')⁻¹`.

The **tie relations** of the index `i` at the primes of `J' ⊆ J`
(`TauCeti.GaloisRep.tieRelations`) are the relations `z(γ v) = s v i • z(φ v)` and
`z((c (γ v))⁻¹) = s v i • z((c (φ v))⁻¹)` on cocycles `z`, as members of
`TauCeti.cocycleTieRelation`; with `TauCeti.cocycleSelmerModule` they cut out the tied Selmer
modules.

## Main definitions

* `TauCeti.GaloisRep.IsTiedPrimes`: a set of tied primes.
* `TauCeti.GaloisRep.IsNewAuxiliaryPrime`: a new auxiliary prime.
* `TauCeti.GaloisRep.tieRelations`: the tie relations at a set of primes.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC): `New.Selmer.IsTiedPrimes` and
`New.Selmer.tieRelations` in `src/New/Congruences/Selmer/AuxiliaryPrimes.lean`, and
`New.Selmer.IsNewAuxiliaryPrime` in `src/New/Congruences/Selmer/SelmerData.lean`. There the data at
a prime are bundled in a structure with a chosen place of `Eᵃˡᵍ`, and complex conjugation is fixed;
here they are families `Q`, `φ`, `γ`, `χ` indexed by the places, read through the predicate
`IsAuxPrimeData` of main, and `c` is a parameter.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.GaloisRep

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι O : Type*}

/-- A **set of tied primes** for the set `S₀` of places, the endomorphism `c` of `G_E`, the
conditions `U i` on `G_E`, the set `W ⊆ G_E` and the level `N`: an auxiliary set `J` for `S₀` with a
first prime `P₀ ∈ J`, where each `v ∈ J` carries auxiliary prime data `(Q v, φ v, γ v, χ v)` for
`ℓ ^ N` relative to the places above `ℓ`, and slopes `s v i`. For `v ≠ P₀` in `J` the character of
`P₀` is `1` and the other characters of `J` are `0` at `φ v`; `φ P₀ ∈ W` and `P₀` has slope `0`;
no place of `S₀` and no other prime of `J` contains the norm of `P₀`; and `U i` holds at `φ v` and
`(c (φ v))⁻¹` where `s v i ≠ 0`. -/
structure IsTiedPrimes [Zero O] (ℓ : ℕ) (S₀ : Set (HeightOneSpectrum (𝓞 E)))
    (c : Field.absoluteGaloisGroup E →* Field.absoluteGaloisGroup E)
    (U : ι → Field.absoluteGaloisGroup E → Prop) (W : Set (Field.absoluteGaloisGroup E)) (N : ℕ)
    (P₀ : HeightOneSpectrum (𝓞 E)) (J : Finset (HeightOneSpectrum (𝓞 E)))
    (Q : HeightOneSpectrum (𝓞 E) → Ideal (integralClosure (𝓞 E) (AlgebraicClosure E)))
    [∀ v, (Q v).IsPrime] (φ γ : HeightOneSpectrum (𝓞 E) → Field.absoluteGaloisGroup E)
    (χ : HeightOneSpectrum (𝓞 E) → Field.absoluteGaloisGroup E →* Multiplicative (ZMod (ℓ ^ N)))
    (s : HeightOneSpectrum (𝓞 E) → ι → O) : Prop where
  /-- `J` is an auxiliary set for `S₀`. -/
  isAuxiliarySet : IsAuxiliarySet S₀ J
  /-- The first prime lies in `J`. -/
  first_mem : P₀ ∈ J
  /-- Each `v ∈ J` carries auxiliary prime data for `ℓ ^ N` relative to the places above `ℓ`. -/
  isAuxPrimeData (v : HeightOneSpectrum (𝓞 E)) (hv : v ∈ J) :
    IsAuxPrimeData {w | (ℓ : 𝓞 E) ∈ w.asIdeal} v (ℓ ^ N) (Q v) (φ v) (γ v) (χ v)
  /-- For `v ≠ P₀` in `J`, `χ P₀ (φ v)` is `1 ∈ ℤ/ℓ^N`. -/
  apply_first (v : HeightOneSpectrum (𝓞 E)) (hv : v ∈ J) (hvP₀ : v ≠ P₀) :
    χ P₀ (φ v) = Multiplicative.ofAdd 1
  /-- For `v ≠ P₀` and `w ≠ P₀` in `J`, `χ w (φ v)` is `0 ∈ ℤ/ℓ^N`. -/
  apply_of_ne_first (v : HeightOneSpectrum (𝓞 E)) (hv : v ∈ J) (hvP₀ : v ≠ P₀)
    (w : HeightOneSpectrum (𝓞 E)) (hw : w ∈ J) (hwP₀ : w ≠ P₀) : χ w (φ v) = 1
  /-- The Frobenius element of the first prime lies in `W`. -/
  φ_first_mem : φ P₀ ∈ W
  /-- The first prime has slope `0` for every index. -/
  slope_first : s P₀ = 0
  /-- No place of `S₀` and no prime of `J` other than `P₀` contains the norm of `P₀`. -/
  natCard_notMem (v : HeightOneSpectrum (𝓞 E)) (hv : v ∈ S₀ ∨ v ∈ J ∧ v ≠ P₀) :
    ((Nat.card (𝓞 E ⧸ P₀.asIdeal) : ℕ) : 𝓞 E) ∉ v.asIdeal
  /-- Where the slope of the index `i` at `v` is not zero, `U i` holds at `φ v` and at
  `(c (φ v))⁻¹`. -/
  U_of_slope_ne_zero (v : HeightOneSpectrum (𝓞 E)) (hv : v ∈ J) (i : ι) (hs : s v i ≠ 0) :
    U i (φ v) ∧ U i (c (φ v))⁻¹

/-- A **new auxiliary prime** for the index `i` and the tied primes `J` with first prime `P₀`
(their data `φ v` and `χ v`): a prime `P` of prime norm with auxiliary prime data
`(Q', φ', γ', χ')` for `ℓ ^ N` relative to every set of places inside `(J ∖ {P₀}) ∪ {w ∣ ℓ}`, such
that `P` and its conjugate lie outside `J ∪ S₀`, `P` does not contain the norm of `P₀`,
`χ' φ' = 0`, `χ v φ'` is `1` for `v = P₀` and `0` for the other `v ∈ J`, and `U i` holds at `φ'`
and at `(c φ')⁻¹`. -/
structure IsNewAuxiliaryPrime (ℓ : ℕ) (S₀ : Set (HeightOneSpectrum (𝓞 E)))
    (c : Field.absoluteGaloisGroup E →* Field.absoluteGaloisGroup E)
    (U : ι → Field.absoluteGaloisGroup E → Prop) (N : ℕ) (P₀ : HeightOneSpectrum (𝓞 E))
    (J : Finset (HeightOneSpectrum (𝓞 E)))
    (φ : HeightOneSpectrum (𝓞 E) → Field.absoluteGaloisGroup E)
    (χ : HeightOneSpectrum (𝓞 E) → Field.absoluteGaloisGroup E →* Multiplicative (ZMod (ℓ ^ N)))
    (i : ι) (P : HeightOneSpectrum (𝓞 E))
    (Q' : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))) [Q'.IsPrime]
    (φ' γ' : Field.absoluteGaloisGroup E)
    (χ' : Field.absoluteGaloisGroup E →* Multiplicative (ZMod (ℓ ^ N))) : Prop where
  /-- `P` has prime norm. -/
  prime_natCard : (Nat.card (𝓞 E ⧸ P.asIdeal)).Prime
  /-- `P` is not in `J`. -/
  notMem : P ∉ J
  /-- The conjugate of `P` is not in `J`. -/
  conjPlace_notMem : P.conjPlace ∉ J
  /-- `P` is not in `S₀`. -/
  notMem_left : P ∉ S₀
  /-- The conjugate of `P` is not in `S₀`. -/
  conjPlace_notMem_left : P.conjPlace ∉ S₀
  /-- `P` does not contain the norm of `P₀`. -/
  natCard_notMem : ((Nat.card (𝓞 E ⧸ P₀.asIdeal) : ℕ) : 𝓞 E) ∉ P.asIdeal
  /-- `(Q', φ', γ', χ')` are auxiliary prime data at `P` relative to every set of places inside
  `(J ∖ {P₀}) ∪ {w ∣ ℓ}`. -/
  isAuxPrimeData (T : Set (HeightOneSpectrum (𝓞 E)))
    (hT : T ⊆ (↑J \ {P₀}) ∪ {w | (ℓ : 𝓞 E) ∈ w.asIdeal}) :
    IsAuxPrimeData T P (ℓ ^ N) Q' φ' γ' χ'
  /-- The character of `P` vanishes at its Frobenius element. -/
  apply_φ' : χ' φ' = 1
  /-- The character of `P₀` takes the value `1 ∈ ℤ/ℓ^N` at `φ'`. -/
  apply_first : χ P₀ φ' = Multiplicative.ofAdd 1
  /-- The characters of the primes of `J` other than `P₀` vanish at `φ'`. -/
  apply_of_ne_first (v : HeightOneSpectrum (𝓞 E)) (hv : v ∈ J) (hvP₀ : v ≠ P₀) : χ v φ' = 1
  /-- `U i` holds at `φ'` and at `(c φ')⁻¹`. -/
  U_φ' : U i φ' ∧ U i (c φ')⁻¹

variable (A : Type*) [CommSemiring O] [Ring A] [Algebra O A] in
/-- The **tie relations** of the index `i` at the primes of `J'`: for `v ∈ J'` the relations
`z(γ v) = s v i • z(φ v)` and `z((c (γ v))⁻¹) = s v i • z((c (φ v))⁻¹)` on cocycles `z`, as
`TauCeti.cocycleTieRelation`s with coefficients in `A`. -/
def tieRelations {G V : Type*} [Group G] (c : G →* G) (J' : Finset V) (γ φ : V → G)
    (s : V → ι → O) (i : ι) :
    Set (G →₀ A) :=
  {R | ∃ v ∈ J', R = cocycleTieRelation A (γ v) (φ v) (s v i) ∨
    R = cocycleTieRelation A (c (γ v))⁻¹ (c (φ v))⁻¹ (s v i)}

section tieRelations

variable {A : Type*} [CommSemiring O] [Ring A] [Algebra O A] {G V : Type*} [Group G]
  {c : G →* G} {J' : Finset V} {γ φ : V → G} {s : V → ι → O} {i : ι}

/-- Membership in the tie relations: a tie relation at `v ∈ J'` or at its conjugate. -/
theorem mem_tieRelations_iff {R : G →₀ A} :
    R ∈ tieRelations A c J' γ φ s i ↔ ∃ v ∈ J', R = cocycleTieRelation A (γ v) (φ v) (s v i) ∨
      R = cocycleTieRelation A (c (γ v))⁻¹ (c (φ v))⁻¹ (s v i) :=
  Iff.rfl

/-- The tie relation at `v ∈ J'` is a tie relation. -/
theorem cocycleTieRelation_mem_tieRelations {v : V} (hv : v ∈ J') :
    cocycleTieRelation A (γ v) (φ v) (s v i) ∈ tieRelations A c J' γ φ s i :=
  ⟨v, hv, .inl rfl⟩

/-- The tie relation at the conjugate of `v ∈ J'` is a tie relation. -/
theorem cocycleTieRelation_inv_mem_tieRelations {v : V} (hv : v ∈ J') :
    cocycleTieRelation A (c (γ v))⁻¹ (c (φ v))⁻¹ (s v i) ∈ tieRelations A c J' γ φ s i :=
  ⟨v, hv, .inr rfl⟩

/-- The tie relations grow with the set of primes. -/
theorem tieRelations_mono {J'' : Finset V} (h : J' ⊆ J'') :
    tieRelations A c J' γ φ s i ⊆ tieRelations A c J'' γ φ s i :=
  fun _ ⟨v, hv, hR⟩ ↦ ⟨v, h hv, hR⟩

end tieRelations

namespace IsTiedPrimes

variable [Zero O] {ℓ : ℕ} {S₀ : Set (HeightOneSpectrum (𝓞 E))}
  {c : Field.absoluteGaloisGroup E →* Field.absoluteGaloisGroup E}
  {U : ι → Field.absoluteGaloisGroup E → Prop} {W : Set (Field.absoluteGaloisGroup E)} {N : ℕ}
  {P₀ : HeightOneSpectrum (𝓞 E)} {J : Finset (HeightOneSpectrum (𝓞 E))}
  {Q : HeightOneSpectrum (𝓞 E) → Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))}
  [∀ v, (Q v).IsPrime] {φ γ : HeightOneSpectrum (𝓞 E) → Field.absoluteGaloisGroup E}
  {χ : HeightOneSpectrum (𝓞 E) → Field.absoluteGaloisGroup E →* Multiplicative (ZMod (ℓ ^ N))}
  {s : HeightOneSpectrum (𝓞 E) → ι → O}

/-- A prime of a set of tied primes has a nonzero slope only away from the first prime. -/
theorem ne_first_of_slope_ne_zero (hJ : IsTiedPrimes ℓ S₀ c U W N P₀ J Q φ γ χ s)
    {v : HeightOneSpectrum (𝓞 E)} {i : ι} (hs : s v i ≠ 0) : v ≠ P₀ := by
  rintro rfl
  exact hs (by rw [hJ.slope_first, Pi.zero_apply])

end IsTiedPrimes

end TauCeti.GaloisRep
