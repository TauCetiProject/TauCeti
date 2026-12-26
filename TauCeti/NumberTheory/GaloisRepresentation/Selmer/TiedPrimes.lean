/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.AuxiliaryPrime.Basic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.TieDefect

/-!
# Tied primes and new auxiliary primes

Let `E` be a CM field, `G_E = Gal(E^alg/E)` (`Field.absoluteGaloisGroup E`, the group `Gal(Ω/E)` of
`TauCeti.GaloisRep.SelmerDatum` at `Ω = AlgebraicClosure E`), `ℓ` a prime and `N` a level, and let
`c : G_E →* G_E` be an endomorphism, in the application conjugation by a lift of complex
conjugation; write `φ^{-c} = (c φ)⁻¹`. Selmer groups of a family of data `i : ι` are cut down by
*ties* at auxiliary primes: at a place `v`, with tame generator `γ_v`, Frobenius element `φ_v` and
slope `s_v(i)`, the values of a cocycle are asked to satisfy `z(γ_v) = s_v(i) • z(φ_v)`, and the
same at `conj v` with `γ_v^{-c}` and `φ_v^{-c}`.

## Main definitions

* `TauCeti.GaloisRep.AuxPrimeTuple E q`: a place `Q` of `E^alg` (a prime of the integral closure
  of `𝓞 E`), two elements `φ`, `γ` of `G_E` and a character `G_E → ℤ/q`, the data of which
  `TauCeti.GaloisRep.IsAuxPrimeData` is a property, which `AuxPrimeTuple.IsData` restates.
* `TauCeti.GaloisRep.IsTiedPrimes ℓ S₀ U W N c P₀ J d s`: `J` is a set of tied primes with first
  prime `P₀ ∈ J`, for the finite set `S₀`, the conditions `U i` on `G_E`, the set `W ⊆ G_E` and the
  level `N`. Each `v ∈ J` carries auxiliary prime data `d v` for `ℓ ^ N` relative to the places
  above `ℓ`, and slopes `s v i`. The set `J` is auxiliary for `S₀`; for `v ≠ P₀` in `J` and `w ∈ J`,
  `λ_w(φ_v) = 1` if `w = P₀` and `0` otherwise; `φ_{P₀} ∈ W` and `s_{P₀} = 0`; no place of `S₀` and
  no `v ∈ J ∖ {P₀}` divides the norm of `P₀`; and where `s v i ≠ 0`, `U i` holds at `φ_v` and at
  `φ_v^{-c}`.
* `TauCeti.GaloisRep.tieRelations A c J d s i`: the tie relations of index `i` at the places of
  `J` and their conjugates, as `TauCeti.cocycleTieRelation`s.
* `TauCeti.GaloisRep.IsNewAuxiliaryPrime ℓ S₀ U N c P₀ J d i P e`: `P` is a new auxiliary prime
  for the datum `i`, with data `e`: `P` has prime norm, `P, conj P ∉ J ∪ S₀`, `P` does not divide
  the norm of `P₀`, the data are auxiliary prime data at `P` relative to `(J ∖ {P₀}) ∪ {w ∣ ℓ}`,
  `λ(φ) = 0`, `λ_v(φ) = 1` for `v = P₀` and `0` for the other `v ∈ J`, and `U i` holds at `φ` and at
  `φ^{-c}`.

## Main results

* `TauCeti.GaloisRep.tieRelations_def`: `tieRelations` as the range of a family of
  `TauCeti.cocycleTieRelation`s indexed by `J ⊕ J`, the form taken by
  `TauCeti.length_quotient_cocycleSelmerModule_tie_le`.
* `TauCeti.GaloisRep.mem_tieRelations_iff`: the tie relations of index `i` are the two relations
  at each `v ∈ J`.
* `TauCeti.GaloisRep.tieRelations_mono`, `TauCeti.GaloisRep.tieRelations_insert`: `tieRelations`
  is monotone in `J`, and adding a place adds its two relations.
* `TauCeti.GaloisRep.tieRelations_congr`, `TauCeti.GaloisRep.IsTiedPrimes.congr`,
  `TauCeti.GaloisRep.IsNewAuxiliaryPrime.congr`: the tie relations and both predicates depend
  only on the data and the slopes at the places of `J`.
* `TauCeti.GaloisRep.mem_cocycleSelmerModule_union_tieRelations_iff`: a cocycle obeys the tie
  relations of index `i` exactly when `z(γ_v) = s v i • z(φ_v)` and
  `z(γ_v^{-c}) = s v i • z(φ_v^{-c})` for every `v ∈ J`.
* `TauCeti.GaloisRep.IsTiedPrimes.isData_of_subset`: the data at `v ∈ J` are auxiliary
  prime data relative to every set of places above `ℓ`.
* `TauCeti.GaloisRep.IsTiedPrimes.first_slope_apply`: every slope at the first prime is `0`.
* `TauCeti.GaloisRep.IsNewAuxiliaryPrime.isData_of_subset`: the data of a new auxiliary
  prime are auxiliary prime data relative to every subset of `(J ∖ {P₀}) ∪ {w ∣ ℓ}`.
* `TauCeti.GaloisRep.IsNewAuxiliaryPrime.isAuxiliarySet_insert`: adding a new auxiliary prime to
  a set of tied primes gives an auxiliary set for `S₀`.
* `TauCeti.GaloisRep.IsNewAuxiliaryPrime.conjPlace_ne`,
  `TauCeti.GaloisRep.IsNewAuxiliaryPrime.ne_of_mem`: a new auxiliary prime is split and lies
  outside `J`.

## Implementation notes

The endomorphism `c` is an arbitrary argument, as in `TauCeti.GaloisRep.SelmerDatum`, and nothing
here uses a property of it; the conjugate ties are meant for `c` the conjugation by a lift of
complex conjugation (`RingEquiv.algAutCongr`, as in
`TauCeti/NumberTheory/GaloisRepresentation/FromU1/Conjugation.lean`). The places above `ℓ`
are the `w` with `(ℓ : 𝓞 E) ∈ w.asIdeal`, as in `TauCeti.GaloisRep.SelmerDatum`. Data at the
places of `J` form a function on all finite places, of which only the values on `J` matter (the
`congr` lemmas). A new auxiliary prime is asked to carry auxiliary prime data relative to
`(J ∖ {P₀}) ∪ {w ∣ ℓ}` only; relative to its subsets this follows
(`IsNewAuxiliaryPrime.isData_of_subset`).

## Provenance

The notions follow `New.Selmer.IsTiedPrimes` and `New.Selmer.tieRelations` in
`grh/src/New/Congruences/Selmer/AuxiliaryPrimes.lean`, and `New.Selmer.IsNewAuxiliaryPrime` in
`grh/src/New/Congruences/Selmer/SelmerData.lean`, of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0,
Copyright 2026 Anthropic, PBC). **Adapted, not copied**: the data at a place are main's
`TauCeti.GaloisRep.IsAuxPrimeData` on a bundle `TauCeti.GaloisRep.AuxPrimeTuple`, the slopes are a
separate function, the conjugation is the endomorphism `c`, and the tie relations are main's
`TauCeti.cocycleTieRelation` over any `O`-algebra, indexed by `J ⊕ J` in place of `J × Bool`.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.GaloisRep

variable (E : Type) [Field E]

/-- A place `Q` of `E^alg` (a prime of the integral closure of `𝓞 E` in `E^alg`), two elements
`frob` and `tameGenerator` of `G_E` and a character `G_E → ℤ/q`: the data of which
`TauCeti.GaloisRep.IsAuxPrimeData` is a property. -/
@[ext]
structure AuxPrimeTuple (q : ℕ) where
  /-- The place of `E^alg`. -/
  place : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))
  /-- The place is a prime ideal. -/
  isPrime : place.IsPrime
  /-- The Frobenius element. -/
  frob : Field.absoluteGaloisGroup E
  /-- The tame generator. -/
  tameGenerator : Field.absoluteGaloisGroup E
  /-- The character, with values in `ℤ/q` written multiplicatively. -/
  character : Field.absoluteGaloisGroup E →* Multiplicative (ZMod q)

attribute [instance] AuxPrimeTuple.isPrime

variable {E}

/-- The **tie relations** of index `i` at the places of `J` and their conjugates: for `v ∈ J`, the
relations `z(γ_v) = s v i • z(φ_v)` (left summand) and `z(γ_v^{-c}) = s v i • z(φ_v^{-c})` (right
summand), as `TauCeti.cocycleTieRelation`s with values in the `O`-algebra `A`. -/
noncomputable def tieRelations {ι O : Type*} (A : Type*) [CommSemiring O] [Ring A] [Algebra O A]
    {q : ℕ} (c : Field.absoluteGaloisGroup E →* Field.absoluteGaloisGroup E)
    (J : Finset (HeightOneSpectrum (𝓞 E))) (d : HeightOneSpectrum (𝓞 E) → AuxPrimeTuple E q)
    (s : HeightOneSpectrum (𝓞 E) → ι → O) (i : ι) : Set (Field.absoluteGaloisGroup E →₀ A) :=
  Set.range fun p : J ⊕ J ↦ cocycleTieRelation A
    (Sum.elim (fun v : J ↦ (d v).tameGenerator) (fun v : J ↦ (c (d v).tameGenerator)⁻¹) p)
    (Sum.elim (fun v : J ↦ (d v).frob) (fun v : J ↦ (c (d v).frob)⁻¹) p)
    (Sum.elim (fun v : J ↦ s v i) (fun v : J ↦ s v i) p)

/-- `tieRelations` is the range of a family of `TauCeti.cocycleTieRelation`s indexed by
`J ⊕ J`. -/
theorem tieRelations_def {ι O : Type*} (A : Type*) [CommSemiring O] [Ring A] [Algebra O A]
    {q : ℕ} (c : Field.absoluteGaloisGroup E →* Field.absoluteGaloisGroup E)
    (J : Finset (HeightOneSpectrum (𝓞 E))) (d : HeightOneSpectrum (𝓞 E) → AuxPrimeTuple E q)
    (s : HeightOneSpectrum (𝓞 E) → ι → O) (i : ι) :
    tieRelations A c J d s i = Set.range fun p : J ⊕ J ↦ cocycleTieRelation A
      (Sum.elim (fun v : J ↦ (d v).tameGenerator) (fun v : J ↦ (c (d v).tameGenerator)⁻¹) p)
      (Sum.elim (fun v : J ↦ (d v).frob) (fun v : J ↦ (c (d v).frob)⁻¹) p)
      (Sum.elim (fun v : J ↦ s v i) (fun v : J ↦ s v i) p) :=
  (rfl)

/-- The tie relations of index `i` are, for each `v ∈ J`, the relation `z(γ_v) = s v i • z(φ_v)`
and the relation `z(γ_v^{-c}) = s v i • z(φ_v^{-c})`. -/
theorem mem_tieRelations_iff {ι O A : Type*} [CommSemiring O] [Ring A] [Algebra O A] {q : ℕ}
    {c : Field.absoluteGaloisGroup E →* Field.absoluteGaloisGroup E}
    {J : Finset (HeightOneSpectrum (𝓞 E))} {d : HeightOneSpectrum (𝓞 E) → AuxPrimeTuple E q}
    {s : HeightOneSpectrum (𝓞 E) → ι → O} {i : ι} {x : Field.absoluteGaloisGroup E →₀ A} :
    x ∈ tieRelations A c J d s i ↔ ∃ v ∈ J,
      x = cocycleTieRelation A (d v).tameGenerator (d v).frob (s v i) ∨
        x = cocycleTieRelation A (c (d v).tameGenerator)⁻¹ (c (d v).frob)⁻¹ (s v i) := by
  simp only [tieRelations_def, Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr,
    Subtype.exists, exists_prop, ← exists_or, ← and_or_left, eq_comm (a := x)]

/-- `tieRelations` is monotone in the set of places. -/
theorem tieRelations_mono {ι O A : Type*} [CommSemiring O] [Ring A] [Algebra O A] {q : ℕ}
    {c : Field.absoluteGaloisGroup E →* Field.absoluteGaloisGroup E}
    {J J' : Finset (HeightOneSpectrum (𝓞 E))} {d : HeightOneSpectrum (𝓞 E) → AuxPrimeTuple E q}
    {s : HeightOneSpectrum (𝓞 E) → ι → O} {i : ι} (h : J' ⊆ J) :
    tieRelations A c J' d s i ⊆ tieRelations A c J d s i := fun _ hx ↦
  mem_tieRelations_iff.mpr <| (mem_tieRelations_iff.mp hx).imp fun _ ⟨hv, hx⟩ ↦ ⟨h hv, hx⟩

/-- The tie relations at `insert P J` are those at `J` and the two relations at `P`. -/
theorem tieRelations_insert {ι O A : Type*} [CommSemiring O] [Ring A] [Algebra O A] {q : ℕ}
    [DecidableEq (HeightOneSpectrum (𝓞 E))]
    {c : Field.absoluteGaloisGroup E →* Field.absoluteGaloisGroup E}
    {J : Finset (HeightOneSpectrum (𝓞 E))} {d : HeightOneSpectrum (𝓞 E) → AuxPrimeTuple E q}
    {s : HeightOneSpectrum (𝓞 E) → ι → O} {i : ι} {P : HeightOneSpectrum (𝓞 E)} :
    tieRelations A c (insert P J) d s i = tieRelations A c J d s i ∪
      {cocycleTieRelation A (d P).tameGenerator (d P).frob (s P i),
        cocycleTieRelation A (c (d P).tameGenerator)⁻¹ (c (d P).frob)⁻¹ (s P i)} := by
  ext x
  simp only [Set.mem_union, mem_tieRelations_iff, Finset.exists_mem_insert, Set.mem_insert_iff,
    Set.mem_singleton_iff, or_comm]

/-- The tie relations of index `i` depend only on the data and the slopes of index `i` at the
places of `J`. -/
theorem tieRelations_congr {ι O A : Type*} [CommSemiring O] [Ring A] [Algebra O A] {q : ℕ}
    {c : Field.absoluteGaloisGroup E →* Field.absoluteGaloisGroup E}
    {J : Finset (HeightOneSpectrum (𝓞 E))} {d d' : HeightOneSpectrum (𝓞 E) → AuxPrimeTuple E q}
    {s s' : HeightOneSpectrum (𝓞 E) → ι → O} {i : ι} (hd : ∀ v ∈ J, d v = d' v)
    (hs : ∀ v ∈ J, s v i = s' v i) : tieRelations A c J d s i = tieRelations A c J d' s' i := by
  ext x
  rw [mem_tieRelations_iff, mem_tieRelations_iff]
  exact exists_congr fun v ↦ and_congr_right fun hv ↦ by rw [hd v hv, hs v hv]

/-- A function `z` lies in the cocycle Selmer module with the tie relations of index `i`
adjoined exactly when it lies in the original module and, for every `v ∈ J`,
`z(γ_v) = s v i • z(φ_v)` and `z(γ_v^{-c}) = s v i • z(φ_v^{-c})`. -/
theorem mem_cocycleSelmerModule_union_tieRelations_iff {ι O A V : Type*} [CommSemiring O]
    [Ring A] [Algebra O A] [AddCommMonoid V] [Module O V] [Module A V] [IsScalarTower O A V]
    {q : ℕ} (c : Field.absoluteGaloisGroup E →* Field.absoluteGaloisGroup E)
    (J : Finset (HeightOneSpectrum (𝓞 E))) (d : HeightOneSpectrum (𝓞 E) → AuxPrimeTuple E q)
    (s : HeightOneSpectrum (𝓞 E) → ι → O) (i : ι) (ρ : Field.absoluteGaloisGroup E → A)
    (X : Set (Field.absoluteGaloisGroup E)) (L : Set (Field.absoluteGaloisGroup E →₀ A))
    (z : Field.absoluteGaloisGroup E → V) :
    z ∈ cocycleSelmerModule O V ρ X (L ∪ tieRelations A c J d s i) ↔
      z ∈ cocycleSelmerModule O V ρ X L ∧ ∀ v ∈ J,
        z (d v).tameGenerator = s v i • z (d v).frob ∧
          z (c (d v).tameGenerator)⁻¹ = s v i • z (c (d v).frob)⁻¹ := by
  rw [tieRelations_def, mem_cocycleSelmerModule_union_range_cocycleTieRelation_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Subtype.forall, forall_and]

variable [NumberField E] [IsCMField E]

/-- `d` are auxiliary prime data at `P` for `q` relative to `T`. -/
abbrev AuxPrimeTuple.IsData {q : ℕ} (d : AuxPrimeTuple E q) (T : Set (HeightOneSpectrum (𝓞 E)))
    (P : HeightOneSpectrum (𝓞 E)) : Prop :=
  IsAuxPrimeData T P q d.place d.frob d.tameGenerator d.character

open scoped Classical in
/-- **Tied primes.** `J` is a *set of tied primes* with first prime `P₀`, for the finite set `S₀`,
the conditions `U i` on `G_E`, the set `W ⊆ G_E` and the level `N`, with auxiliary prime data `d v`
and slopes `s v` at `v ∈ J`, if: `J` is auxiliary for `S₀` and contains `P₀`; `d v` are auxiliary
prime data at `v` for `ℓ ^ N` relative to the places above `ℓ`; for `v ≠ P₀` in `J` and `w ∈ J`, the
character of `w` is `1` at `φ_v` if `w = P₀` and `0` otherwise; `φ_{P₀} ∈ W` and `s P₀ = 0`; no
place of `S₀` and no `v ∈ J ∖ {P₀}` divides the norm of `P₀`; and where `s v i ≠ 0`, `U i` holds at
`φ_v` and at `φ_v^{-c} = (c φ_v)⁻¹`. -/
structure IsTiedPrimes (ℓ : ℕ) {ι O : Type*} [Zero O] (S₀ : Finset (HeightOneSpectrum (𝓞 E)))
    (U : ι → Field.absoluteGaloisGroup E → Prop) (W : Set (Field.absoluteGaloisGroup E)) (N : ℕ)
    (c : Field.absoluteGaloisGroup E →* Field.absoluteGaloisGroup E)
    (P₀ : HeightOneSpectrum (𝓞 E)) (J : Finset (HeightOneSpectrum (𝓞 E)))
    (d : HeightOneSpectrum (𝓞 E) → AuxPrimeTuple E (ℓ ^ N))
    (s : HeightOneSpectrum (𝓞 E) → ι → O) : Prop where
  /-- `J` is auxiliary for `S₀`. -/
  isAuxiliarySet : IsAuxiliarySet S₀ J
  /-- The first prime lies in `J`. -/
  first_mem : P₀ ∈ J
  /-- The data at `v ∈ J` are auxiliary prime data relative to the places above `ℓ`. -/
  isData (v : HeightOneSpectrum (𝓞 E)) (hv : v ∈ J) :
    (d v).IsData {w | (ℓ : 𝓞 E) ∈ w.asIdeal} v
  /-- For `v ≠ P₀`, the character of `w ∈ J` is `1` at `φ_v` if `w = P₀` and `0` otherwise. -/
  character_frob (v : HeightOneSpectrum (𝓞 E)) (hv : v ∈ J) (hvP₀ : v ≠ P₀)
    (w : HeightOneSpectrum (𝓞 E)) (hw : w ∈ J) :
    (d w).character (d v).frob = if w = P₀ then Multiplicative.ofAdd 1 else 1
  /-- The Frobenius element of the first prime lies in `W`. -/
  first_frob_mem : (d P₀).frob ∈ W
  /-- The slopes at the first prime vanish. -/
  first_slope : s P₀ = 0
  /-- No place of `S₀` and no `v ∈ J ∖ {P₀}` divides the norm of `P₀`. -/
  card_notMem (v : HeightOneSpectrum (𝓞 E)) (hv : v ∈ S₀ ∨ v ∈ J ∧ v ≠ P₀) :
    (Nat.card (𝓞 E ⧸ P₀.asIdeal) : 𝓞 E) ∉ v.asIdeal
  /-- Where the slope is nonzero, `U i` holds at `φ_v` and at `φ_v^{-c}`. -/
  apply_frob_of_slope_ne_zero (v : HeightOneSpectrum (𝓞 E)) (hv : v ∈ J) (i : ι)
    (hs : s v i ≠ 0) : U i (d v).frob ∧ U i (c (d v).frob)⁻¹

namespace IsTiedPrimes

variable {ℓ : ℕ} {ι O : Type*} [Zero O] {S₀ : Finset (HeightOneSpectrum (𝓞 E))}
  {U : ι → Field.absoluteGaloisGroup E → Prop} {W : Set (Field.absoluteGaloisGroup E)} {N : ℕ}
  {c : Field.absoluteGaloisGroup E →* Field.absoluteGaloisGroup E}
  {P₀ : HeightOneSpectrum (𝓞 E)} {J : Finset (HeightOneSpectrum (𝓞 E))}
  {d : HeightOneSpectrum (𝓞 E) → AuxPrimeTuple E (ℓ ^ N)} {s : HeightOneSpectrum (𝓞 E) → ι → O}

/-- The data at `v ∈ J` are auxiliary prime data relative to every set of places above `ℓ`. -/
theorem isData_of_subset (h : IsTiedPrimes ℓ S₀ U W N c P₀ J d s)
    {v : HeightOneSpectrum (𝓞 E)} (hv : v ∈ J) {T : Set (HeightOneSpectrum (𝓞 E))}
    (hT : T ⊆ {w | (ℓ : 𝓞 E) ∈ w.asIdeal}) : (d v).IsData T v :=
  (h.isData v hv).anti hT

/-- The slopes at the first prime vanish. -/
theorem first_slope_apply (h : IsTiedPrimes ℓ S₀ U W N c P₀ J d s) (i : ι) : s P₀ i = 0 :=
  congrFun h.first_slope i

/-- Being a set of tied primes depends only on the data and the slopes at the places of `J`. -/
theorem congr (h : IsTiedPrimes ℓ S₀ U W N c P₀ J d s)
    {d' : HeightOneSpectrum (𝓞 E) → AuxPrimeTuple E (ℓ ^ N)}
    {s' : HeightOneSpectrum (𝓞 E) → ι → O} (hd : ∀ v ∈ J, d v = d' v)
    (hs : ∀ v ∈ J, s v = s' v) : IsTiedPrimes ℓ S₀ U W N c P₀ J d' s' :=
  { h with
    isData v hv := hd v hv ▸ h.isData v hv
    character_frob v hv hvP₀ w hw := hd v hv ▸ hd w hw ▸ h.character_frob v hv hvP₀ w hw
    first_frob_mem := hd P₀ h.first_mem ▸ h.first_frob_mem
    first_slope := hs P₀ h.first_mem ▸ h.first_slope
    apply_frob_of_slope_ne_zero v hv i hi :=
      hd v hv ▸ h.apply_frob_of_slope_ne_zero v hv i (hs v hv ▸ hi) }

end IsTiedPrimes

open scoped Classical in
/-- **New auxiliary primes.** Given tied primes `J` with first prime `P₀` and data `d`, a place `P`
with data `e` is a *new auxiliary prime* for the datum `i` if: `P` has prime norm;
`P, conj P ∉ J ∪ S₀`; `P` does not divide the norm of `P₀`; `e` are auxiliary prime data at `P`
for `ℓ ^ N` relative to `(J ∖ {P₀}) ∪ {w ∣ ℓ}`; the character of `e` vanishes at its Frobenius
element `φ`; the character of `v ∈ J` is `1` at `φ` if `v = P₀` and `0` otherwise; and `U i` holds
at `φ` and at `φ^{-c} = (c φ)⁻¹`. -/
structure IsNewAuxiliaryPrime (ℓ : ℕ) {ι : Type*} (S₀ : Finset (HeightOneSpectrum (𝓞 E)))
    (U : ι → Field.absoluteGaloisGroup E → Prop) (N : ℕ)
    (c : Field.absoluteGaloisGroup E →* Field.absoluteGaloisGroup E)
    (P₀ : HeightOneSpectrum (𝓞 E)) (J : Finset (HeightOneSpectrum (𝓞 E)))
    (d : HeightOneSpectrum (𝓞 E) → AuxPrimeTuple E (ℓ ^ N)) (i : ι)
    (P : HeightOneSpectrum (𝓞 E)) (e : AuxPrimeTuple E (ℓ ^ N)) : Prop where
  /-- `P` has prime norm. -/
  prime_card : (Nat.card (𝓞 E ⧸ P.asIdeal)).Prime
  /-- `P ∉ J`. -/
  notMem : P ∉ J
  /-- `conj P ∉ J`. -/
  conjPlace_notMem : P.conjPlace ∉ J
  /-- `P ∉ S₀`. -/
  notMem_left : P ∉ S₀
  /-- `conj P ∉ S₀`. -/
  conjPlace_notMem_left : P.conjPlace ∉ S₀
  /-- `P` does not divide the norm of `P₀`. -/
  card_notMem : (Nat.card (𝓞 E ⧸ P₀.asIdeal) : 𝓞 E) ∉ P.asIdeal
  /-- `e` are auxiliary prime data at `P` relative to `(J ∖ {P₀}) ∪ {w ∣ ℓ}`. -/
  isData : e.IsData ((↑J \ {P₀} : Set _) ∪ {w | (ℓ : 𝓞 E) ∈ w.asIdeal}) P
  /-- The character of `e` vanishes at its Frobenius element. -/
  character_frob_self : e.character e.frob = 1
  /-- The character of `v ∈ J` is `1` at `φ` if `v = P₀` and `0` otherwise. -/
  character_frob (v : HeightOneSpectrum (𝓞 E)) (hv : v ∈ J) :
    (d v).character e.frob = if v = P₀ then Multiplicative.ofAdd 1 else 1
  /-- `U i` holds at `φ` and at `φ^{-c}`. -/
  apply_frob : U i e.frob ∧ U i (c e.frob)⁻¹

namespace IsNewAuxiliaryPrime

variable {ℓ : ℕ} {ι : Type*} {S₀ : Finset (HeightOneSpectrum (𝓞 E))}
  {U : ι → Field.absoluteGaloisGroup E → Prop} {N : ℕ}
  {c : Field.absoluteGaloisGroup E →* Field.absoluteGaloisGroup E}
  {P₀ : HeightOneSpectrum (𝓞 E)} {J : Finset (HeightOneSpectrum (𝓞 E))}
  {d : HeightOneSpectrum (𝓞 E) → AuxPrimeTuple E (ℓ ^ N)} {i : ι}
  {P : HeightOneSpectrum (𝓞 E)} {e : AuxPrimeTuple E (ℓ ^ N)}

/-- The data of a new auxiliary prime are auxiliary prime data relative to every subset of
`(J ∖ {P₀}) ∪ {w ∣ ℓ}`. -/
theorem isData_of_subset (h : IsNewAuxiliaryPrime ℓ S₀ U N c P₀ J d i P e)
    {T : Set (HeightOneSpectrum (𝓞 E))}
    (hT : T ⊆ (↑J \ {P₀} : Set _) ∪ {w | (ℓ : 𝓞 E) ∈ w.asIdeal}) : e.IsData T P :=
  h.isData.anti hT

/-- A new auxiliary prime is split: `conj P ≠ P`. -/
theorem conjPlace_ne (h : IsNewAuxiliaryPrime ℓ S₀ U N c P₀ J d i P e) : P.conjPlace ≠ P :=
  h.isData.conjPlace_ne

/-- A new auxiliary prime differs from every place of `J`. -/
theorem ne_of_mem (h : IsNewAuxiliaryPrime ℓ S₀ U N c P₀ J d i P e)
    {v : HeightOneSpectrum (𝓞 E)} (hv : v ∈ J) : P ≠ v :=
  fun hPv ↦ h.notMem (hPv ▸ hv)

/-- Being a new auxiliary prime depends only on the data at the places of `J`. -/
theorem congr (h : IsNewAuxiliaryPrime ℓ S₀ U N c P₀ J d i P e)
    {d' : HeightOneSpectrum (𝓞 E) → AuxPrimeTuple E (ℓ ^ N)} (hd : ∀ v ∈ J, d v = d' v) :
    IsNewAuxiliaryPrime ℓ S₀ U N c P₀ J d' i P e :=
  { h with character_frob v hv := hd v hv ▸ h.character_frob v hv }

/-- Adding a new auxiliary prime to an auxiliary set for `S₀` gives an auxiliary set for `S₀`. -/
theorem isAuxiliarySet_insert [DecidableEq (HeightOneSpectrum (𝓞 E))]
    (h : IsNewAuxiliaryPrime ℓ S₀ U N c P₀ J d i P e) (hJ : IsAuxiliarySet S₀ J) :
    IsAuxiliarySet S₀ (insert P J) :=
  hJ.insert h.notMem_left h.prime_card h.conjPlace_notMem_left h.conjPlace_ne
    h.conjPlace_notMem

end IsNewAuxiliaryPrime

end TauCeti.GaloisRep
