/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Matsumoto.Isomorphism
public import TauCeti.RingTheory.MilnorK.RatFunc

import TauCeti.FieldTheory.MilnorK.RestrictionKernel

/-!
# `K₂` of a field along field extensions

Matsumoto's theorem identifies `K₂(F)` of a field `F`, the kernel of `St(F) → GL(F)`, with the
degree-two Milnor K-group `K_2ᴹ(F)`, naturally in `F`
(`TauCeti.MilnorK.degreeTwoEquivAlgebraicK2`). This file transports two facts about restriction
along field extensions from Milnor K-theory to `K₂`.

* For the rational function field `F(t)`, the map `K₂(F) → K₂(F(t))` induced by the inclusion of
  constants is split injective. The retraction sends the Steinberg symbol `{f, g}` to
  `{lc f, lc g}`, where `lc` is the leading coefficient `RatFunc.leadingCoeffHom`; it is the
  leading-coefficient specialization of Milnor K-theory
  (`TauCeti.MilnorK.degreeLeadingCoeffSpecialization`).
* For every field homomorphism `F → L`, the kernel of `K₂(F) → K₂(L)` is torsion. This is
  `TauCeti.MilnorK.isOfFinAddOrder_of_degreeMap_algebraMap_eq_zero` in degree two: a relation in
  `K₂(L)` already holds in a finitely generated subextension, which is reached from `F` by
  rational function fields, along which restriction is injective, and finite extensions, along
  which the kernel is killed by the degree. The same holds for a homomorphism from `F` to a
  nonzero commutative ring `L`, by passing to a residue field of `L`.

## Main definitions

* `TauCeti.AlgebraicK2.leadingCoeffSpecialization F`: the retraction `K₂(F(t)) → K₂(F)`,
  `{f, g} ↦ {lc f, lc g}`.

## Main results

* `TauCeti.AlgebraicK2.leadingCoeffSpecialization_steinbergSymbol`: its value on symbols.
* `TauCeti.AlgebraicK2.leadingCoeffSpecialization_map_C`: it retracts `K₂(F) → K₂(F(t))`, which
  is therefore injective (`TauCeti.AlgebraicK2.map_ratFunc_C_injective`).
* `TauCeti.AlgebraicK2.isOfFinOrder_of_map_eq_one`, `TauCeti.AlgebraicK2.ker_map_le_torsion`: the
  kernel of `K₂(F) → K₂(L)` is torsion for every ring homomorphism from `F` to a nonzero
  commutative ring `L`, such as a field.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Examples 6.1.2 and 6.1.3.
-/

public section

noncomputable section

namespace TauCeti.AlgebraicK2

open MilnorK

/-! ### The rational function field -/

section RatFunc

variable (F : Type*) [Field F]

/-- The **leading-coefficient specialization** `K₂(F(t)) → K₂(F)`, sending the Steinberg symbol
`{f, g}` to `{lc f, lc g}` (`TauCeti.AlgebraicK2.leadingCoeffSpecialization_steinbergSymbol`), where
`lc` is the leading coefficient `RatFunc.leadingCoeffHom`. It is the leading-coefficient
specialization `TauCeti.MilnorK.degreeLeadingCoeffSpecialization` of `K_2ᴹ`, read through
Matsumoto's theorem, and it retracts the map induced by the inclusion of constants
(`TauCeti.AlgebraicK2.leadingCoeffSpecialization_map_C`). -/
def leadingCoeffSpecialization : AlgebraicK2 (RatFunc F) →* AlgebraicK2 F :=
  MonoidHom.toAdditive.symm <|
    (degreeTwoEquivAlgebraicK2 F).toAddMonoidHom.comp <|
      (degreeLeadingCoeffSpecialization F 2).toAddMonoidHom.comp
        (degreeTwoEquivAlgebraicK2 (RatFunc F)).symm.toAddMonoidHom

variable {F}

/-- The leading-coefficient specialization of `K₂(F(t))` is the leading-coefficient
specialization of `K_2ᴹ(F(t))`, read through Matsumoto's theorem. -/
theorem ofMul_leadingCoeffSpecialization (x : AlgebraicK2 (RatFunc F)) :
    Additive.ofMul (leadingCoeffSpecialization F x) =
      degreeTwoEquivAlgebraicK2 F (degreeLeadingCoeffSpecialization F 2
        ((degreeTwoEquivAlgebraicK2 (RatFunc F)).symm (Additive.ofMul x))) := (rfl)

/-- The leading-coefficient specialization sends the Steinberg symbol `{f, g}` to
`{lc f, lc g}`. -/
@[simp]
theorem leadingCoeffSpecialization_steinbergSymbol (f g : (RatFunc F)ˣ) :
    leadingCoeffSpecialization F (steinbergSymbol f g (mul_comm' f g)) =
      steinbergSymbol (Units.map (RatFunc.leadingCoeffHom (K := F) : RatFunc F →* F) f)
        (Units.map (RatFunc.leadingCoeffHom (K := F) : RatFunc F →* F) g) (mul_comm' _ _) := by
  apply Additive.ofMul.injective
  rw [ofMul_leadingCoeffSpecialization, ← degreeTwoEquivAlgebraicK2_ofUnit_mul (F := F)]
  refine congrArg (degreeTwoEquivAlgebraicK2 F) (Subtype.ext ?_)
  rw [coe_degreeLeadingCoeffSpecialization_apply,
    coe_degreeTwoEquivAlgebraicK2_symm_steinbergSymbol, map_mul,
    leadingCoeffSpecialization_ofUnit, leadingCoeffSpecialization_ofUnit]

/-- The leading-coefficient specialization retracts the map `K₂(F) → K₂(F(t))` induced by the
inclusion of constants. -/
@[simp]
theorem leadingCoeffSpecialization_map_C (x : AlgebraicK2 F) :
    leadingCoeffSpecialization F (map (RatFunc.C : F →+* RatFunc F) x) = x := by
  apply Additive.ofMul.injective
  rw [ofMul_leadingCoeffSpecialization, degreeTwoEquivAlgebraicK2_symm_ofMul_map,
    degreeLeadingCoeffSpecialization_degreeMap_C, AddEquiv.apply_symm_apply]

/-- The leading-coefficient specialization composed with the map induced by the inclusion of
constants is the identity of `K₂(F)`. -/
theorem leadingCoeffSpecialization_comp_map_C :
    (leadingCoeffSpecialization F).comp (map (RatFunc.C : F →+* RatFunc F)) = MonoidHom.id _ :=
  MonoidHom.ext leadingCoeffSpecialization_map_C

/-- **`K₂(F)` embeds in `K₂(F(t))`**: the map induced by the inclusion of constants is a split
injection, split by `TauCeti.AlgebraicK2.leadingCoeffSpecialization`. -/
theorem map_ratFunc_C_injective : Function.Injective (map (RatFunc.C : F →+* RatFunc F)) :=
  Function.LeftInverse.injective leadingCoeffSpecialization_map_C

/-- The leading-coefficient specialization `K₂(F(t)) → K₂(F)` is surjective. -/
theorem leadingCoeffSpecialization_surjective :
    Function.Surjective (leadingCoeffSpecialization F) :=
  Function.LeftInverse.surjective leadingCoeffSpecialization_map_C

end RatFunc

/-! ### Arbitrary field extensions -/

variable {F L : Type*} [Field F] [CommRing L] [Nontrivial L]

/-- **The kernel of `K₂(F) → K₂(L)` is torsion**: for a homomorphism `f : F → L` from a field to
a nonzero commutative ring, for instance a field, every class of `K₂(F)` that becomes trivial in
`K₂(L)` has finite order. For a general `L`, the class also becomes trivial in `K₂(L ⧸ m)` for a
maximal ideal `m`, and `L ⧸ m` is a field. -/
theorem isOfFinOrder_of_map_eq_one (f : F →+* L) {x : AlgebraicK2 F} (hx : map f x = 1) :
    IsOfFinOrder x := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal L
  let := Ideal.Quotient.field m
  let := ((Ideal.Quotient.mk m).comp f).toAlgebra
  have h := isOfFinAddOrder_of_degreeMap_algebraMap_eq_zero (A := L ⧸ m)
    (x := (degreeTwoEquivAlgebraicK2 F).symm (Additive.ofMul x)) <| by
      rw [← degreeTwoEquivAlgebraicK2_symm_ofMul_map, RingHom.algebraMap_toAlgebra, ← map_map,
        hx, map_one, ofMul_one, map_zero]
  rw [← isOfFinAddOrder_ofMul_iff]
  simpa using (degreeTwoEquivAlgebraicK2 F).toAddMonoidHom.isOfFinAddOrder h

/-- **The kernel of `K₂(F) → K₂(L)` is torsion**: for a homomorphism `f : F → L` from a field to
a nonzero commutative ring, for instance a field, the kernel of the induced map lies in the
torsion subgroup of `K₂(F)`. -/
theorem ker_map_le_torsion (f : F →+* L) : (map f).ker ≤ CommGroup.torsion (AlgebraicK2 F) :=
  fun _ hx ↦ isOfFinOrder_of_map_eq_one f hx

end TauCeti.AlgebraicK2
