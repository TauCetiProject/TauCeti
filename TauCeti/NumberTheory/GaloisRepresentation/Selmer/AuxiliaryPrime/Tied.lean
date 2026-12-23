/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.AuxiliaryPrime
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.TieDefect

import TauCeti.NumberTheory.GaloisRepresentation.FromU1.Decomposition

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

## Main statements

* `TauCeti.GaloisRep.IsTiedPrimes.singleton`: a prime with auxiliary prime data is a set of tied
  primes on its own.
* `TauCeti.GaloisRep.IsTiedPrimes.insert_of_isNewAuxiliaryPrime`: adding a new auxiliary prime
  to a set of tied primes gives a set of tied primes.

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

/-- Updating a family of prime ideals at one point by a prime ideal gives prime ideals. -/
instance _root_.Ideal.isPrime_update {V R : Type*} [CommSemiring R] [DecidableEq V]
    (Q : V → Ideal R) [∀ v, (Q v).IsPrime] (P : V) (Q' : Ideal R) [Q'.IsPrime] (v : V) :
    (Function.update Q P Q' v).IsPrime := by
  by_cases h : v = P
  · rw [h, Function.update_self]; infer_instance
  · rw [Function.update_of_ne h]; infer_instance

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

/-- **A first tied prime.** A prime `P₀` with auxiliary prime data `(Q, φ, γ, χ)` for `ℓ ^ N`
relative to the places above `ℓ`, forming an auxiliary set `{P₀}` for `S₀`, with `φ ∈ W` and with
no place of `S₀` containing its norm, is a set of tied primes `{P₀}` with slope `0`. -/
theorem singleton {Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q.IsPrime]
    {φ γ : Field.absoluteGaloisGroup E}
    {χ : Field.absoluteGaloisGroup E →* Multiplicative (ZMod (ℓ ^ N))}
    (hJ : IsAuxiliarySet S₀ {P₀})
    (hdata : IsAuxPrimeData {w | (ℓ : 𝓞 E) ∈ w.asIdeal} P₀ (ℓ ^ N) Q φ γ χ) (hφ : φ ∈ W)
    (hS₀ : ∀ v ∈ S₀, ((Nat.card (𝓞 E ⧸ P₀.asIdeal) : ℕ) : 𝓞 E) ∉ v.asIdeal) :
    IsTiedPrimes ℓ S₀ c U W N P₀ {P₀} (fun _ ↦ Q) (fun _ ↦ φ) (fun _ ↦ γ) (fun _ ↦ χ)
      (0 : HeightOneSpectrum (𝓞 E) → ι → O) where
  isAuxiliarySet := hJ
  first_mem := Finset.mem_singleton_self P₀
  isAuxPrimeData v hv := by rwa [Finset.mem_singleton.1 hv]
  apply_first v hv hne := absurd (Finset.mem_singleton.1 hv) hne
  apply_of_ne_first v hv hne := absurd (Finset.mem_singleton.1 hv) hne
  φ_first_mem := hφ
  slope_first := rfl
  natCard_notMem v hv := hv.elim (hS₀ v) fun h ↦ absurd (Finset.mem_singleton.1 h.1) h.2
  U_of_slope_ne_zero _ _ _ hs := absurd rfl hs

open scoped Classical in
/-- **Adding a new auxiliary prime to a set of tied primes.** Let `P` be a new auxiliary prime for
the index `i`, with data `(Q', φ', γ', χ')`. Adding `P` with slopes `s'` that vanish away from `i`
gives a set of tied primes `insert P J`. The character `χ'` vanishes at the Frobenius element of
each prime `v ≠ P₀` of `J`, since it comes from `U(1)` for `{v}` and so is trivial on the
decomposition group at `v`. -/
theorem insert_of_isNewAuxiliaryPrime (hp : IsTiedPrimes ℓ S₀ c U W N P₀ J Q φ γ χ s) {i : ι}
    {P : HeightOneSpectrum (𝓞 E)} {Q' : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))}
    [Q'.IsPrime] {φ' γ' : Field.absoluteGaloisGroup E}
    {χ' : Field.absoluteGaloisGroup E →* Multiplicative (ZMod (ℓ ^ N))}
    (hl : IsNewAuxiliaryPrime ℓ S₀ c U N P₀ J φ χ i P Q' φ' γ' χ')
    (s' : ι → O) (hs' : ∀ j, s' j ≠ 0 → j = i) :
    IsTiedPrimes ℓ S₀ c U W N P₀ (insert P J) (Function.update Q P Q') (Function.update φ P φ')
      (Function.update γ P γ') (Function.update χ P χ') (Function.update s P s') := by
  have hdata := hl.isAuxPrimeData {w | (ℓ : 𝓞 E) ∈ w.asIdeal} Set.subset_union_right
  -- `χ'` comes from `U(1)` for `{v}`, so it is trivial on the decomposition group at `Q v`, which
  -- contains the Frobenius element `φ v`
  have hχ (v : HeightOneSpectrum (𝓞 E)) (hv : v ∈ J) (hvP₀ : v ≠ P₀) : χ' (φ v) = 1 := by
    have hd := hp.isAuxPrimeData v hv
    have := hd.liesOver
    have hT : {v} ⊆ (↑J \ {P₀}) ∪ {w | (ℓ : 𝓞 E) ∈ w.asIdeal} := fun w hw ↦ by
      rw [Set.mem_singleton_iff.1 hw]
      exact .inl ⟨hv, hvP₀⟩
    exact (hl.isAuxPrimeData {v} hT).toIsFromU1.apply_eq_one_of_mem_decompositionGroup (.inl rfl)
      hd.isArithFrob.mem_stabilizer
  have hP₀ : P₀ ≠ P := ne_of_mem_of_not_mem hp.first_mem hl.notMem
  have hmem {v : HeightOneSpectrum (𝓞 E)} (hv : v ∈ insert P J) (hvP : v ≠ P) : v ∈ J := by
    simpa [hvP] using hv
  refine ⟨hp.isAuxiliarySet.insert hl.notMem_left hl.prime_natCard hl.conjPlace_notMem_left
    hdata.conjPlace_ne hl.conjPlace_notMem, Finset.mem_insert_of_mem hp.first_mem,
    fun v hv ↦ ?_, fun v hv hvP₀ ↦ ?_, fun v hv hvP₀ w hw hwP₀ ↦ ?_, ?_, ?_,
    fun v hv ↦ ?_, fun v hv j hs ↦ ?_⟩
  · by_cases hvP : v = P
    · subst hvP; simpa using hdata
    · simpa [Function.update_of_ne hvP] using hp.isAuxPrimeData v (hmem hv hvP)
  · rw [Function.update_of_ne hP₀]
    by_cases hvP : v = P
    · subst hvP; simpa using hl.apply_first
    · simpa [Function.update_of_ne hvP] using hp.apply_first v (hmem hv hvP) hvP₀
  · by_cases hvP : v = P <;> by_cases hwP : w = P
    · subst hvP hwP; simpa using hl.apply_φ'
    · subst hvP
      simpa [Function.update_of_ne hwP] using hl.apply_of_ne_first w (hmem hw hwP) hwP₀
    · subst hwP; simpa [Function.update_of_ne hvP] using hχ v (hmem hv hvP) hvP₀
    · simpa [Function.update_of_ne hvP, Function.update_of_ne hwP] using
        hp.apply_of_ne_first v (hmem hv hvP) hvP₀ w (hmem hw hwP) hwP₀
  · simpa [Function.update_of_ne hP₀] using hp.φ_first_mem
  · simpa [Function.update_of_ne hP₀] using hp.slope_first
  · by_cases hvP : v = P
    · subst hvP; exact hl.natCard_notMem
    · refine hp.natCard_notMem v ?_
      rcases hv with hv | ⟨hv, hv₀⟩
      exacts [.inl hv, .inr ⟨hmem hv hvP, hv₀⟩]
  · by_cases hvP : v = P
    · subst hvP
      simp only [Function.update_self] at hs ⊢
      obtain rfl := hs' j hs
      exact hl.U_φ'
    · simp only [Function.update_of_ne hvP] at hs ⊢
      exact hp.U_of_slope_ne_zero v (hmem hv hvP) j hs

end IsTiedPrimes

end TauCeti.GaloisRep
