/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.SInteger
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Matsumoto.Unramified.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField.Extension

import TauCeti.RingTheory.DedekindDomain.AdicValuation.ProductFormula

/-!
# The unramified subgroup of `K₂` of the fraction field of a Dedekind domain

Let `R` be a Dedekind domain with fraction field `F`. Its height-one primes `𝔭`, with the
`𝔭`-adic valuations `v_𝔭`, are a family of surjective discrete valuations of finite character on
`F`, and the residue field of `v_𝔭` is `R ⧸ 𝔭`. So the tame symbols of `F` at the primes of `R` are
homomorphisms

`∂_𝔭 : K₂(F) → (R ⧸ 𝔭)ˣ`,

which make up one homomorphism `K₂(F) → ⨁ 𝔭, (R ⧸ 𝔭)ˣ`. Its kernel is the subgroup of the classes
that are unramified at every prime of `R` (`TauCeti.AlgebraicK2.unramifiedSubgroup`), and it
contains the image of `K₂(R)`. More generally the image of `K₂` of the ring of `S`-integers is
unramified outside `S`. For a number field these are the maps of the localization sequences

`K₂(𝒪_{F,S}) → K₂(F) → ⨁ 𝔭 ∉ S, (𝒪_F ⧸ 𝔭)ˣ`.

This file proves that the composites in these sequences are trivial. It does not prove exactness.

For a homomorphism `A → B` of Dedekind domains that extends to the fraction fields, restriction
carries the classes unramified outside `S` to classes unramified outside the primes above `S`.

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.algebraicK2TameHom 𝔭`: the tame symbol `K₂(F) → (R ⧸ 𝔭)ˣ`.
* `TauCeti.AlgebraicK2.totalTameHom R`: the homomorphism `K₂(F) → ⨁ 𝔭, (R ⧸ 𝔭)ˣ` that they form.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.algebraicK2TameHom_steinbergSymbol_of_valuation_eq_one`: `∂_𝔭`
  kills the symbols of two units at `𝔭`.
* `IsDedekindDomain.HeightOneSpectrum.coe_algebraicK2TameHom_steinbergSymbol_of_ord_eq_one`: `∂_𝔭`
  sends `{a, t}` to the class of `a`, for `a ∈ R` outside `𝔭` and `t` of order one at `𝔭`.
* `TauCeti.AlgebraicK2.map_algebraMap_mem_unramifiedSubgroup`: the image of `K₂(R)` is unramified.
* `TauCeti.AlgebraicK2.map_algebraMap_integer_mem_unramifiedOutside`: the image of `K₂` of the ring
  of `S`-integers is unramified outside `S`.
* `TauCeti.AlgebraicK2.map_algebraMap_mem_unramifiedOutside_of_mem`,
  `TauCeti.AlgebraicK2.map_algebraMap_mem_unramifiedSubgroup_of_mem`: restriction along a
  homomorphism of Dedekind domains preserves unramified classes.
* `TauCeti.AlgebraicK2.ker_totalTameHom`: the kernel of `K₂(F) → ⨁ 𝔭, (R ⧸ 𝔭)ˣ` is the
  unramified subgroup.
* `TauCeti.AlgebraicK2.exists_finite_mem_unramifiedOutside_valuation`: every class of `K₂(F)` is
  unramified outside a finite set of primes.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Lemma 6.3, p. 234, and Localization Theorem 6.5, p. 236.
-/

public section

noncomputable section

open IsDedekindDomain TauCeti

open scoped DirectSum WithZero

/-! ### The tame symbol at a prime -/

namespace IsDedekindDomain.HeightOneSpectrum

variable {R F : Type*} [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F] (𝔭 : HeightOneSpectrum R)

/-- The **tame symbol at a prime `𝔭`** of a Dedekind domain `R` with fraction field `F`: the
homomorphism `K₂(F) → (R ⧸ 𝔭)ˣ` given by the tame symbol of the `𝔭`-adic valuation and the
identification of its residue field with `R ⧸ 𝔭`. -/
def algebraicK2TameHom : AlgebraicK2 F →* (R ⧸ 𝔭.asIdeal)ˣ :=
  (Units.mapEquiv (𝔭.quotientEquivResidueField F).symm.toMulEquiv).toMonoidHom.comp
    (𝔭.valuation F).algebraicK2TameSymbolHom

/-- The identification of `R ⧸ 𝔭` with the residue field of the `𝔭`-adic valuation carries the tame
symbol at `𝔭` to the tame symbol of that valuation. -/
@[simp]
theorem map_quotientEquivResidueField_algebraicK2TameHom (x : AlgebraicK2 F) :
    Units.map (𝔭.quotientEquivResidueField F : _ →* _) (𝔭.algebraicK2TameHom x) =
      (𝔭.valuation F).algebraicK2TameSymbolHom x := by
  ext
  simp [algebraicK2TameHom]

/-- The tame symbol at `𝔭` is trivial exactly when the tame symbol of the `𝔭`-adic valuation is. -/
theorem algebraicK2TameHom_eq_one_iff {x : AlgebraicK2 F} :
    𝔭.algebraicK2TameHom x = 1 ↔ (𝔭.valuation F).algebraicK2TameSymbolHom x = 1 := by
  rw [← map_quotientEquivResidueField_algebraicK2TameHom,
    map_eq_one_iff _ (Units.map_injective (𝔭.quotientEquivResidueField F).injective)]

/-- The tame symbol at `𝔭` kills the Steinberg symbol of two units at `𝔭`. -/
@[simp]
theorem algebraicK2TameHom_steinbergSymbol_of_valuation_eq_one {f g : Fˣ}
    (hf : 𝔭.valuation F f = 1) (hg : 𝔭.valuation F g = 1) (h : Commute f g) :
    𝔭.algebraicK2TameHom (steinbergSymbol f g h) = 1 :=
  𝔭.algebraicK2TameHom_eq_one_iff.2 <|
    (𝔭.valuation F).algebraicK2TameSymbolHom_steinbergSymbol_coe_coe
      ⟨f, (Valuation.mem_unitGroup_iff _ _ _).2 hf⟩ ⟨g, (Valuation.mem_unitGroup_iff _ _ _).2 hg⟩ h

/-- The tame symbol at `𝔭` sends `{a, t}` to the class of `a`, for `a ∈ R` outside `𝔭` and `t` of
order one at `𝔭`. -/
theorem coe_algebraicK2TameHom_steinbergSymbol_of_ord_eq_one {a : R} (ha : a ∉ 𝔭.asIdeal) {f t : Fˣ}
    (hf : (f : F) = algebraMap R F a) (ht : (𝔭.valuation F).ord (t : F) = 1) (h : Commute f t) :
    (𝔭.algebraicK2TameHom (steinbergSymbol f t h) : R ⧸ 𝔭.asIdeal) = Ideal.Quotient.mk _ a := by
  have hfu : f ∈ (𝔭.valuation F).valuationSubring.unitGroup := by
    rw [Valuation.mem_unitGroup_iff, hf]
    exact 𝔭.valuation_eq_one_iff_notMem.2 ha
  have key := congrArg Units.val
    (𝔭.map_quotientEquivResidueField_algebraicK2TameHom (steinbergSymbol f t h))
  rw [(𝔭.valuation F).algebraicK2TameSymbolHom_steinbergSymbol_coe_of_ord_eq_one ⟨f, hfu⟩ ht h,
    ValuationSubring.coe_unitGroupToResidueFieldUnits_apply, ← IsLocalRing.residue_def,
    Units.coe_map, MonoidHom.coe_ofClass] at key
  refine (𝔭.quotientEquivResidueField F).injective (key.trans ?_)
  rw [quotientEquivResidueField_mk]
  exact congrArg (IsLocalRing.residue _)
    (Subtype.ext ((ValuationSubring.coe_unitGroupMulEquiv_apply _ _).trans hf))

/-- The tame symbol at `𝔭` is onto `(R ⧸ 𝔭)ˣ`. -/
theorem algebraicK2TameHom_surjective :
    Function.Surjective (𝔭.algebraicK2TameHom : AlgebraicK2 F →* (R ⧸ 𝔭.asIdeal)ˣ) := by
  rw [algebraicK2TameHom, MonoidHom.coe_comp]
  exact (Units.mapEquiv (𝔭.quotientEquivResidueField F).symm.toMulEquiv).surjective.comp
    ((𝔭.valuation F).algebraicK2TameSymbolHom_surjective (𝔭.valuation_surjective F))

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.AlgebraicK2

/-! ### Unramified classes -/

section Unramified

variable {R F : Type*} [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F]

/-- **The image of `K₂(R) → K₂(F)` is unramified** at every prime of the Dedekind domain `R`. -/
theorem map_algebraMap_mem_unramifiedSubgroup (x : AlgebraicK2 R) :
    map (algebraMap R F) x ∈ unramifiedSubgroup fun 𝔭 : HeightOneSpectrum R ↦ 𝔭.valuation F :=
  map_mem_unramifiedSubgroup_of_forall_le_one (fun 𝔭 ↦ 𝔭.valuation_le_one) x

variable {S : Set (HeightOneSpectrum R)}

/-- **The image of `K₂` of the `S`-integers is unramified outside `S`.** -/
theorem map_algebraMap_integer_mem_unramifiedOutside (x : AlgebraicK2 (S.integer F)) :
    map (algebraMap (S.integer F) F) x ∈
      unramifiedOutside (fun 𝔭 : HeightOneSpectrum R ↦ 𝔭.valuation F) S :=
  map_mem_unramifiedOutside_of_forall_le_one (fun _ h𝔭 r ↦ S.integer_valuation_le_one F r h𝔭) x

/-- The Steinberg symbol of two `S`-units is unramified outside `S`. -/
theorem steinbergSymbol_mem_unramifiedOutside_of_mem_unit {f g : Fˣ} (hf : f ∈ S.unit F)
    (hg : g ∈ S.unit F) (h : Commute f g) :
    steinbergSymbol f g h ∈
      unramifiedOutside (fun 𝔭 : HeightOneSpectrum R ↦ 𝔭.valuation F) S :=
  steinbergSymbol_mem_unramifiedOutside
    (fun _ h𝔭 ↦ (Valuation.mem_unitGroup_iff _ _ _).2 (S.unit_valuation_eq_one F ⟨f, hf⟩ h𝔭))
    (fun _ h𝔭 ↦ (Valuation.mem_unitGroup_iff _ _ _).2 (S.unit_valuation_eq_one F ⟨g, hg⟩ h𝔭)) h

end Unramified

/-! ### Extensions -/

section Extension

variable {A B F E : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Field F] [Field E] [Algebra F E] [Algebra A F] [IsFractionRing A F] [Algebra A E]
  [IsScalarTower A F E] [Algebra B E] [IsFractionRing B E] [IsScalarTower A B E]

/-- **Restriction preserves the classes unramified outside a set.** Let `A → B` be a homomorphism of
Dedekind domains that extends to the fraction fields `F → E`. A class of `K₂(F)` that is unramified
outside a set `S` of primes of `A` goes to a class of `K₂(E)` that is unramified outside the primes
of `B` above those in `S`. -/
theorem map_algebraMap_mem_unramifiedOutside_of_mem {S : Set (HeightOneSpectrum A)}
    {x : AlgebraicK2 F}
    (hx : x ∈ unramifiedOutside (fun 𝔭 : HeightOneSpectrum A ↦ 𝔭.valuation F) S) :
    map (algebraMap F E) x ∈ unramifiedOutside (fun 𝔓 : HeightOneSpectrum B ↦ 𝔓.valuation E)
      {𝔓 | ∃ 𝔭 ∈ S, 𝔓.asIdeal.LiesOver 𝔭.asIdeal} := by
  refine map_mem_unramifiedOutside (fun 𝔓 h𝔓 ↦ ?_) hx
  by_cases h : 𝔓.asIdeal.under A = ⊥
  · -- `𝔓` lies over the zero ideal, so its valuation is trivial on `F`.
    refine .inl fun r ↦ ?_
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) r
    have hb' : algebraMap A B b ∉ 𝔓.asIdeal := fun hmem ↦
      nonZeroDivisors.ne_zero hb ((Submodule.eq_bot_iff _).1 h b hmem)
    rw [map_div₀, ← IsScalarTower.algebraMap_apply A F E, ← IsScalarTower.algebraMap_apply A F E,
      IsScalarTower.algebraMap_apply A B E, IsScalarTower.algebraMap_apply A B E, map_div₀,
      𝔓.valuation_eq_one_iff_notMem.2 hb', div_one]
    exact 𝔓.valuation_le_one _
  · let 𝔭 : HeightOneSpectrum A := ⟨𝔓.asIdeal.under A, inferInstance, h⟩
    have : 𝔓.asIdeal.LiesOver 𝔭.asIdeal := Ideal.over_under 𝔓.asIdeal
    exact .inr ⟨𝔭, fun h𝔭 ↦ h𝔓 ⟨𝔭, h𝔭, this⟩, 𝔭.valuation_surjective F,
      fun r ↦ (𝔭.valuation_algebraMap_le_one_iff_of_liesOver 𝔓 r).2⟩

/-- **Restriction preserves unramified classes.** Let `A → B` be a homomorphism of Dedekind domains
that extends to the fraction fields `F → E`. A class of `K₂(F)` that is unramified at every prime of
`A` goes to a class of `K₂(E)` that is unramified at every prime of `B`. -/
theorem map_algebraMap_mem_unramifiedSubgroup_of_mem {x : AlgebraicK2 F}
    (hx : x ∈ unramifiedSubgroup fun 𝔭 : HeightOneSpectrum A ↦ 𝔭.valuation F) :
    map (algebraMap F E) x ∈ unramifiedSubgroup fun 𝔓 : HeightOneSpectrum B ↦ 𝔓.valuation E := by
  rw [← unramifiedOutside_empty] at hx ⊢
  simpa using map_algebraMap_mem_unramifiedOutside_of_mem (B := B) (E := E) hx

end Extension

/-! ### The total tame symbol -/

section Total

variable (R : Type*) {F : Type*} [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F]

/-- The **total tame symbol** `K₂(F) → ⨁ 𝔭, (R ⧸ 𝔭)ˣ` of the fraction field `F` of a Dedekind domain
`R`: the homomorphism whose coordinate at `𝔭` is the tame symbol at `𝔭`
(`TauCeti.AlgebraicK2.totalTameHom_apply`). -/
def totalTameHom :
    Additive (AlgebraicK2 F) →+ ⨁ 𝔭 : HeightOneSpectrum R, Additive (R ⧸ 𝔭.asIdeal)ˣ :=
  (DirectSum.map fun 𝔭 : HeightOneSpectrum R ↦
    (Units.mapEquiv (𝔭.quotientEquivResidueField F).symm.toMulEquiv).toMonoidHom.toAdditive).comp
    (totalTameSymbolHom (fun 𝔭 : HeightOneSpectrum R ↦ 𝔭.valuation F)
      fun f ↦ HeightOneSpectrum.finite_setOf_ord_valuation_ne_zero (f : F))

/-- The coordinate at `𝔭` of the total tame symbol is the tame symbol at `𝔭`. -/
@[simp]
theorem totalTameHom_apply (x : Additive (AlgebraicK2 F)) (𝔭 : HeightOneSpectrum R) :
    totalTameHom R x 𝔭 = .ofMul (𝔭.algebraicK2TameHom x.toMul) := by
  simp [totalTameHom, HeightOneSpectrum.algebraicK2TameHom]

/-- The total tame symbol of a class is trivial exactly when the class is unramified at every prime
of `R`. -/
theorem totalTameHom_eq_zero_iff {x : Additive (AlgebraicK2 F)} :
    totalTameHom R x = 0 ↔
      x.toMul ∈ unramifiedSubgroup fun 𝔭 : HeightOneSpectrum R ↦ 𝔭.valuation F := by
  simp [DirectSum.ext_iff, HeightOneSpectrum.algebraicK2TameHom_eq_one_iff]

/-- **The kernel of the total tame symbol** `K₂(F) → ⨁ 𝔭, (R ⧸ 𝔭)ˣ` is the subgroup of the classes
that are unramified at every prime of `R`. -/
theorem ker_totalTameHom :
    (totalTameHom R (F := F)).ker =
      (unramifiedSubgroup fun 𝔭 : HeightOneSpectrum R ↦ 𝔭.valuation F).toAddSubgroup := by
  ext x
  rw [AddMonoidHom.mem_ker, totalTameHom_eq_zero_iff, Additive.mem_toAddSubgroup]

/-- The composite `K₂(R) → K₂(F) → ⨁ 𝔭, (R ⧸ 𝔭)ˣ` is trivial. -/
@[simp]
theorem totalTameHom_map_algebraMap (x : AlgebraicK2 R) :
    totalTameHom R (.ofMul (map (algebraMap R F) x)) = 0 :=
  (totalTameHom_eq_zero_iff R).2 (map_algebraMap_mem_unramifiedSubgroup x)

/-- Every class of `K₂(F)` is unramified outside a finite set of primes of `R`. -/
theorem exists_finite_mem_unramifiedOutside_valuation (x : AlgebraicK2 F) :
    ∃ S : Set (HeightOneSpectrum R), S.Finite ∧
      x ∈ unramifiedOutside (fun 𝔭 : HeightOneSpectrum R ↦ 𝔭.valuation F) S :=
  exists_finite_mem_unramifiedOutside _
    (fun f ↦ HeightOneSpectrum.finite_setOf_ord_valuation_ne_zero (f : F)) x

end Total

end TauCeti.AlgebraicK2
