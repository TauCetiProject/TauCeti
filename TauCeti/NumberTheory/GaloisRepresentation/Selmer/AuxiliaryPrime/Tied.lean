/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.AuxiliaryPrime.Basic
public import TauCeti.RingTheory.Ideal.Basic

import TauCeti.NumberTheory.GaloisRepresentation.FromU1.Decomposition
import TauCeti.NumberTheory.GaloisRepresentation.Selmer.AuxiliaryPrime.Existence
import TauCeti.NumberTheory.NumberField.ResidueDegree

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
with auxiliary prime data `(Q', φ', γ', χ')` relative to `(J ∖ {P₀}) ∪ {w ∣ ℓ}`, and so relative to
every set of places inside it (`TauCeti.GaloisRep.IsAuxPrimeData.anti`), such that `χ' φ' = 0`,
`χ v φ'` is `1` for `v = P₀` and `0` for the other `v ∈ J`, and `U i` holds at `φ'` and `(c φ')⁻¹`.

For each index `i`, the elements `φ v`, `γ v` and the slopes `s v i` of a set of tied primes are the
input of the tie relations `TauCeti.tieRelations`, which cut the tied Selmer modules out of
`TauCeti.cocycleSelmerModule`.

## Main definitions

* `TauCeti.GaloisRep.IsTiedPrimes`: a set of tied primes.
* `TauCeti.GaloisRep.IsNewAuxiliaryPrime`: a new auxiliary prime.

## Main statements

* `TauCeti.GaloisRep.IsTiedPrimes.singleton`: a prime `P₀` with auxiliary prime data and slope
  `0`, with `{P₀}` auxiliary for `S₀`, `φ P₀ ∈ W` and no place of `S₀` containing its norm, forms a
  set of tied primes `{P₀}`.
* `TauCeti.GaloisRep.IsTiedPrimes.exists_singleton`: for a finite set `S₀` and `ℓ ≠ 0`, a
  neighbourhood of an element of the normal closure of inertia above `S₀` away from `ℓ` contains
  the Frobenius element of some first tied prime.
* `TauCeti.GaloisRep.IsTiedPrimes.insert_of_isNewAuxiliaryPrime`: adding a new auxiliary prime
  to a set of tied primes gives a set of tied primes.
* `TauCeti.GaloisRep.IsTiedPrimes.apply_tameGenerator_eq_ite`: for `v, w ∈ J`, the character
  `χ w` is `1 ∈ ℤ/ℓ^N` at the tame generator `γ v` if `w = v` and `0` otherwise.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC): `New.Selmer.IsTiedPrimes` in
`src/New/Congruences/Selmer/AuxiliaryPrimes.lean`, and `New.Selmer.IsNewAuxiliaryPrime` and
`New.Selmer.IsTiedPrimes.insert_of_isNewAuxiliaryPrime` (statement and proof) and
`New.Selmer.IsTiedPrimes.character_tameGenerator_eq_ite` (statement and proof idea, as
`TauCeti.GaloisRep.IsTiedPrimes.apply_tameGenerator_eq_ite`) in
`src/New/Congruences/Selmer/SelmerData.lean`. `TauCeti.GaloisRep.IsTiedPrimes.singleton` is adapted
from the last step of `New.Selmer.exists_isTiedPrimes_singleton` in
`src/New/Congruences/Selmer/Descent.lean`. `TauCeti.GaloisRep.IsTiedPrimes.exists_singleton`
adapts the existence argument of that theorem. There the
data at a prime are bundled in a structure with a chosen place of `Eᵃˡᵍ`, and complex conjugation is
fixed; here they are families `Q`, `φ`, `γ`, `χ` indexed by the places, read through the predicate
`TauCeti.GaloisRep.IsAuxPrimeData`, and `c` is a parameter.
-/

public section

open IsDedekindDomain NumberField
open scoped Topology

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
  card_first_notMem (v : HeightOneSpectrum (𝓞 E)) (hv : v ∈ S₀ ∨ v ∈ J ∧ v ≠ P₀) :
    ((Nat.card (𝓞 E ⧸ P₀.asIdeal) : ℕ) : 𝓞 E) ∉ v.asIdeal
  /-- Where the slope of the index `i` at `v` is not zero, `U i` holds at `φ v` and at
  `(c (φ v))⁻¹`. -/
  U_of_slope_ne_zero (v : HeightOneSpectrum (𝓞 E)) (hv : v ∈ J) (i : ι) (hs : s v i ≠ 0) :
    U i (φ v) ∧ U i (c (φ v))⁻¹

/-- A **new auxiliary prime** for the index `i` and the tied primes `J` with first prime `P₀` and
characters `χ v`: a prime `P` of prime norm with auxiliary prime data `(Q', φ', γ', χ')` for
`ℓ ^ N` relative to `(J ∖ {P₀}) ∪ {w ∣ ℓ}`, such that `P` and its conjugate lie outside `J ∪ S₀`,
`P` does not contain the norm of `P₀`, `χ' φ' = 0`, `χ v φ'` is `1` for `v = P₀` and `0` for the
other `v ∈ J`, and `U i` holds at `φ'` and at `(c φ')⁻¹`. -/
structure IsNewAuxiliaryPrime (ℓ : ℕ) (S₀ : Set (HeightOneSpectrum (𝓞 E)))
    (c : Field.absoluteGaloisGroup E →* Field.absoluteGaloisGroup E)
    (U : ι → Field.absoluteGaloisGroup E → Prop) (N : ℕ) (P₀ : HeightOneSpectrum (𝓞 E))
    (J : Finset (HeightOneSpectrum (𝓞 E)))
    (χ : HeightOneSpectrum (𝓞 E) → Field.absoluteGaloisGroup E →* Multiplicative (ZMod (ℓ ^ N)))
    (i : ι) (P : HeightOneSpectrum (𝓞 E))
    (Q' : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))) [Q'.IsPrime]
    (φ' γ' : Field.absoluteGaloisGroup E)
    (χ' : Field.absoluteGaloisGroup E →* Multiplicative (ZMod (ℓ ^ N))) : Prop where
  /-- `P` has prime norm. -/
  prime_card : (Nat.card (𝓞 E ⧸ P.asIdeal)).Prime
  /-- `P` is not in `J`. -/
  notMem : P ∉ J
  /-- The conjugate of `P` is not in `J`. -/
  conjPlace_notMem : P.conjPlace ∉ J
  /-- `P` is not in `S₀`. -/
  notMem_left : P ∉ S₀
  /-- The conjugate of `P` is not in `S₀`. -/
  conjPlace_notMem_left : P.conjPlace ∉ S₀
  /-- `P` does not contain the norm of `P₀`. -/
  card_first_notMem : ((Nat.card (𝓞 E ⧸ P₀.asIdeal) : ℕ) : 𝓞 E) ∉ P.asIdeal
  /-- `(Q', φ', γ', χ')` are auxiliary prime data at `P` relative to `(J ∖ {P₀}) ∪ {w ∣ ℓ}`. -/
  isAuxPrimeData :
    IsAuxPrimeData ((↑J \ {P₀}) ∪ {w | (ℓ : 𝓞 E) ∈ w.asIdeal}) P (ℓ ^ N) Q' φ' γ' χ'
  /-- The character of `P` vanishes at its Frobenius element. -/
  apply_φ' : χ' φ' = 1
  /-- The character of `P₀` takes the value `1 ∈ ℤ/ℓ^N` at `φ'`. -/
  apply_first : χ P₀ φ' = Multiplicative.ofAdd 1
  /-- The characters of the primes of `J` other than `P₀` vanish at `φ'`. -/
  apply_of_ne_first (v : HeightOneSpectrum (𝓞 E)) (hv : v ∈ J) (hvP₀ : v ≠ P₀) : χ v φ' = 1
  /-- `U i` holds at `φ'` and at `(c φ')⁻¹`. -/
  U_φ' : U i φ' ∧ U i (c φ')⁻¹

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

/-- **A first tied prime.** Let `P₀` be a prime with auxiliary prime data `(Q P₀, φ P₀, γ P₀, χ P₀)`
for `ℓ ^ N` relative to the places above `ℓ` and with slope `0`, forming an auxiliary set `{P₀}` for
`S₀`, with `φ P₀ ∈ W` and with no place of `S₀` containing its norm. Then `{P₀}` is a set of tied
primes. -/
theorem singleton (hJ : IsAuxiliarySet S₀ {P₀})
    (hdata : IsAuxPrimeData {w | (ℓ : 𝓞 E) ∈ w.asIdeal} P₀ (ℓ ^ N) (Q P₀) (φ P₀) (γ P₀) (χ P₀))
    (hφ : φ P₀ ∈ W) (hs : s P₀ = 0)
    (hS₀ : ∀ v ∈ S₀, ((Nat.card (𝓞 E ⧸ P₀.asIdeal) : ℕ) : 𝓞 E) ∉ v.asIdeal) :
    IsTiedPrimes ℓ S₀ c U W N P₀ {P₀} Q φ γ χ s where
  isAuxiliarySet := hJ
  first_mem := Finset.mem_singleton_self P₀
  isAuxPrimeData v hv := by
    obtain rfl := Finset.mem_singleton.1 hv
    exact hdata
  apply_first v hv hne := absurd (Finset.mem_singleton.1 hv) hne
  apply_of_ne_first v hv hne := absurd (Finset.mem_singleton.1 hv) hne
  φ_first_mem := hφ
  slope_first := hs
  card_first_notMem v hv := hv.elim (hS₀ v) fun h ↦ absurd (Finset.mem_singleton.1 h.1) h.2
  U_of_slope_ne_zero v hv i hsv := by
    obtain rfl := Finset.mem_singleton.1 hv
    exact absurd (congrFun hs i) hsv

/-- For finite `S₀` and `ℓ ≠ 0`, let `W` be a neighbourhood of an element of the normal closure
of inertia above the places of `S₀` away from `ℓ`. There is a first tied prime with Frobenius
in `W` and with all slopes zero. -/
theorem exists_singleton (hS₀ : S₀.Finite) (hℓ : ℓ ≠ 0) {g₀ : Field.absoluteGaloisGroup E}
    (hg₀ : g₀ ∈ Subgroup.normalClosure (inertiaAbove E (AlgebraicClosure E)
      (S₀ \ {w | (ℓ : 𝓞 E) ∈ w.asIdeal}))) (hW : W ∈ 𝓝 g₀) :
    ∃ (P : HeightOneSpectrum (𝓞 E))
      (Q₀ : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))) (_ : Q₀.IsPrime)
      (φ₀ γ₀ : Field.absoluteGaloisGroup E)
      (χ₀ : Field.absoluteGaloisGroup E →* Multiplicative (ZMod (ℓ ^ N))),
      IsTiedPrimes ℓ S₀ c U W N P {P} (fun _ ↦ Q₀) (fun _ ↦ φ₀) (fun _ ↦ γ₀)
        (fun _ ↦ χ₀) (fun _ ↦ (0 : ι → O)) := by
  let L : Set (HeightOneSpectrum (𝓞 E)) := {w | (ℓ : 𝓞 E) ∈ w.asIdeal}
  -- Avoid every place above a rational prime below a place in `S₀`.
  let R : Set (HeightOneSpectrum (𝓞 E)) :=
    ⋃ v ∈ S₀, {w | (rationalPrimeBelow v : 𝓞 E) ∈ w.asIdeal}
  have hL : L.Finite := by
    simpa only [L] using finite_setOf_mem_asIdeal (Nat.cast_ne_zero.2 hℓ : (ℓ : 𝓞 E) ≠ 0)
  have hR : R.Finite := by
    dsimp only [R]
    exact hS₀.biUnion fun v _ ↦ finite_setOf_mem_asIdeal
      (Nat.cast_ne_zero.2 (prime_rationalPrimeBelow v).ne_zero)
  have hS₀R : S₀ ⊆ R := by
    intro v hv
    simp only [R, Set.mem_iUnion₂, Set.mem_ofPred_eq]
    refine ⟨v, hv, ?_⟩
    exact Ideal.dvd_span_singleton.1 v.asIdeal_dvd_span_singleton_rationalPrimeBelow
  have hLconj : HeightOneSpectrum.conjPlace ⁻¹' L = L := by
    simpa only [L] using HeightOneSpectrum.preimage_conjPlace_setOf_natCast_mem (E := E) ℓ
  have hRinertia : S₀ \ L ⊆ R \ (L ∪ HeightOneSpectrum.conjPlace ⁻¹' L ∪
      {w | ((ℓ ^ N : ℕ) : 𝓞 E) ∈ w.asIdeal}) := by
    rw [hLconj, Set.union_self]
    intro w hw
    simp only [Set.mem_sdiff, Set.mem_union, not_or, Set.mem_ofPred_eq] at hw ⊢
    exact ⟨hS₀R hw.1, hw.2, fun h ↦ hw.2 (by
      simpa only [L, Set.mem_ofPred_eq] using
        w.isPrime.mem_of_pow_mem N (by simpa only [Nat.cast_pow] using h))⟩
  have hgL : g₀ ∈ Subgroup.normalClosure (inertiaAbove E (AlgebraicClosure E) (S₀ \ L)) := by
    simpa only [L] using hg₀
  have hI := inertiaAbove_mono (E := E) (Ω := AlgebraicClosure E) hRinertia
  obtain ⟨P, hP, hconj, hPcard, Q₀, hQ, φ₀, γ₀, χ₀, hφ, -, hdata⟩ :=
    exists_isAuxPrimeData (pow_ne_zero N hℓ) hL hR (Subgroup.normalClosure_mono hI hgL) hW
  have hd := hdata L Set.subset_union_left
  have hJ : IsAuxiliarySet S₀ ({P} : Finset _) := by
    classical
    simpa only [Finset.insert_empty] using
      (IsAuxiliarySet.empty S₀).insert (v := P) (fun h ↦ hP (hS₀R h)) hPcard
        (fun h ↦ hconj (hS₀R h)) hd.conjPlace_ne (Finset.notMem_empty _)
  refine ⟨P, Q₀, hQ, φ₀, γ₀, χ₀, singleton hJ (by simpa only [L] using hd) hφ rfl ?_⟩
  intro v hv hmem
  have hdvd := (v.asIdeal_dvd_span_natCast_iff _).1 (Ideal.dvd_span_singleton.2 hmem)
  have heq := (Nat.prime_dvd_prime_iff_eq (prime_rationalPrimeBelow v) hPcard).1 hdvd
  apply hP
  simp only [R, Set.mem_iUnion₂, Set.mem_ofPred_eq]
  refine ⟨v, hv, ?_⟩
  rw [heq, ← Ideal.absNorm_eq_natCard]
  exact P.asIdeal.absNorm_mem

/-- **Adding a new auxiliary prime to a set of tied primes.** Let `P` be a new auxiliary prime for
the index `i`, with data `(Q', φ', γ', χ')`. Adding `P` with slopes `s'` that vanish away from `i`
gives a set of tied primes `insert P J`. -/
theorem insert_of_isNewAuxiliaryPrime [DecidableEq (HeightOneSpectrum (𝓞 E))]
    (hp : IsTiedPrimes ℓ S₀ c U W N P₀ J Q φ γ χ s) {i : ι}
    {P : HeightOneSpectrum (𝓞 E)} {Q' : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))}
    [Q'.IsPrime] {φ' γ' : Field.absoluteGaloisGroup E}
    {χ' : Field.absoluteGaloisGroup E →* Multiplicative (ZMod (ℓ ^ N))}
    (hl : IsNewAuxiliaryPrime ℓ S₀ c U N P₀ J χ i P Q' φ' γ' χ')
    (s' : ι → O) (hs' : ∀ j, s' j ≠ 0 → j = i) :
    IsTiedPrimes ℓ S₀ c U W N P₀ (insert P J) (Function.update Q P Q') (Function.update φ P φ')
      (Function.update γ P γ') (Function.update χ P χ') (Function.update s P s') := by
  have hdata := hl.isAuxPrimeData.anti Set.subset_union_right
  -- `χ'` comes from `U(1)` for a set containing `v`, so it is trivial on the decomposition group at
  -- `Q v`, which contains the Frobenius element `φ v`
  have hχ (v : HeightOneSpectrum (𝓞 E)) (hv : v ∈ J) (hvP₀ : v ≠ P₀) : χ' (φ v) = 1 := by
    have hd := hp.isAuxPrimeData v hv
    have := hd.liesOver
    exact hl.isAuxPrimeData.toIsFromU1.apply_eq_one_of_mem_decompositionGroup
      (.inl (.inl ⟨hv, hvP₀⟩)) hd.isArithFrob.mem_stabilizer
  have hP₀ : P₀ ≠ P := ne_of_mem_of_not_mem hp.first_mem hl.notMem
  refine ⟨hp.isAuxiliarySet.insert hl.notMem_left hl.prime_card hl.conjPlace_notMem_left
    hdata.conjPlace_ne hl.conjPlace_notMem, Finset.mem_insert_of_mem hp.first_mem,
    fun v hv ↦ ?_, fun v hv hvP₀ ↦ ?_, fun v hv hvP₀ w hw hwP₀ ↦ ?_, ?_, ?_,
    fun v hv ↦ ?_, fun v hv j hs ↦ ?_⟩
  · by_cases hvP : v = P
    · subst hvP; simpa using hdata
    · simpa [Function.update_of_ne hvP] using
        hp.isAuxPrimeData v (Finset.mem_of_mem_insert_of_ne hv hvP)
  · rw [Function.update_of_ne hP₀]
    by_cases hvP : v = P
    · subst hvP; simpa using hl.apply_first
    · simpa [Function.update_of_ne hvP] using
        hp.apply_first v (Finset.mem_of_mem_insert_of_ne hv hvP) hvP₀
  · by_cases hvP : v = P <;> by_cases hwP : w = P
    · subst hvP hwP; simpa using hl.apply_φ'
    · subst hvP
      simpa [Function.update_of_ne hwP] using
        hl.apply_of_ne_first w (Finset.mem_of_mem_insert_of_ne hw hwP) hwP₀
    · subst hwP
      simpa [Function.update_of_ne hvP] using hχ v (Finset.mem_of_mem_insert_of_ne hv hvP) hvP₀
    · simpa [Function.update_of_ne hvP, Function.update_of_ne hwP] using
        hp.apply_of_ne_first v (Finset.mem_of_mem_insert_of_ne hv hvP) hvP₀ w
          (Finset.mem_of_mem_insert_of_ne hw hwP) hwP₀
  · simpa [Function.update_of_ne hP₀] using hp.φ_first_mem
  · simpa [Function.update_of_ne hP₀] using hp.slope_first
  · by_cases hvP : v = P
    · subst hvP; exact hl.card_first_notMem
    · refine hp.card_first_notMem v ?_
      rcases hv with hv | ⟨hv, hv₀⟩
      exacts [.inl hv, .inr ⟨Finset.mem_of_mem_insert_of_ne hv hvP, hv₀⟩]
  · by_cases hvP : v = P
    · subst hvP
      simp only [Function.update_self] at hs ⊢
      obtain rfl := hs' j hs
      exact hl.U_φ'
    · simp only [Function.update_of_ne hvP] at hs ⊢
      exact hp.U_of_slope_ne_zero v (Finset.mem_of_mem_insert_of_ne hv hvP) j hs

/-- **The characters of a set of tied primes at the tame generators.** For `v, w ∈ J`, the
character `χ w` takes the value `1 ∈ ℤ/ℓ^N` at the tame generator `γ v` if `w = v`, and the value
`0` otherwise. -/
theorem apply_tameGenerator_eq_ite [DecidableEq (HeightOneSpectrum (𝓞 E))]
    (hJ : IsTiedPrimes ℓ S₀ c U W N P₀ J Q φ γ χ s) {v w : HeightOneSpectrum (𝓞 E)} (hv : v ∈ J)
    (hw : w ∈ J) : χ w (γ v) = if w = v then Multiplicative.ofAdd 1 else 1 := by
  have hdv := hJ.isAuxPrimeData v hv
  split_ifs with hwv
  · subst hwv
    exact hdv.apply_tameGenerator
  -- `χ w` is unramified at `v`, since `v` is neither `w` nor its conjugate
  have := hdv.liesOver
  have hvw : v ∉ ({w} : Set _) ∪ HeightOneSpectrum.conjPlace ⁻¹' {w} := by
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff, not_or]
    exact ⟨Ne.symm hwv, fun h ↦ hJ.isAuxiliarySet.conjPlace_notMem_self hv (h ▸ hw)⟩
  exact (hJ.isAuxPrimeData w hw).apply_eq_one_of_mem_inertiaGroup hvw hdv.mem_inertiaGroup

end IsTiedPrimes

end TauCeti.GaloisRep
