/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Frobenius
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Basic
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Basic

/-!
# The quadratic character of the idele class group

For a quadratic extension of number fields `E/F`, the continuous character
`quadraticIdeleClassCharacter` on the idele class group of `F` is the pullback of
`Algebra.IsQuadraticExtension.quadraticCharacter` along `ideleClassArtinMap`. It gives the
sign of the global Artin symbol for every embedding of `E` into a separable closure of `F`.
It takes both signs. This character and its complex realization `quadraticHeckeCharacter`
both have order two and kernel equal to the norm group, of index two.

At an unramified finite place, the sign of any uniformizer has order equal to the residue
degree. Thus it is `1` for a split prime and `-1` for an inert prime. Outside a finite set
containing the ramified primes, the value on any uniformizer agrees with the sign of
the ideal-theoretic Artin symbol from `TauCeti.NumberFieldArithmetic.artinHomAway`.

## References

* J. S. Milne, *Class Field Theory*, Chapter V, Proposition 5.2 and Theorem 5.3.
-/

public noncomputable section

namespace TauCeti.ClassFieldTheory

open _root_.NumberField IsDedekindDomain Algebra.IsQuadraticExtension GlobalNumberFields
open scoped nonZeroDivisors

variable (F : Type) [Field F] [NumberField F]

section Character

variable (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]

/-- The continuous sign character of the idele class group of `F` attached to `E/F`. -/
def quadraticIdeleClassCharacter : IdeleClassGroup (𝓞 F) F →ₜ* ℤˣ :=
  letI := NumberField.of_module_finite F E
  ⟨(quadraticCharacter F E).comp (ideleClassArtinMap F E),
    MonoidHom.continuous_of_isOpen_ker _ (Subgroup.isOpen_mono
      (((ideleClassArtinMap F E).ker_le_comap _).trans_eq (MonoidHom.comap_ker _ _))
      (isOpen_ker_ideleClassArtinMap F E))⟩

section Artin

variable [NumberField E]

/-- An idele class has the sign of its Artin symbol in `Gal(E/F)`. -/
@[simp]
theorem quadraticIdeleClassCharacter_apply (c : IdeleClassGroup (𝓞 F) F) :
    quadraticIdeleClassCharacter F E c = quadraticCharacter F E (ideleClassArtinMap F E c) := by
  rw [quadraticIdeleClassCharacter, ContinuousMonoidHom.coe_mk, MonoidHom.comp_apply]

/-- For every embedding of `E` into a separable closure of `F`, the character is the
quadratic sign evaluated on the abelianized global Artin symbol. -/
theorem quadraticIdeleClassCharacter_apply_eq_lift_globalArtinMap
    (ι : E →ₐ[F] SeparableClosure F) (c : IdeleClassGroup (𝓞 F) F) :
    quadraticIdeleClassCharacter F E c =
      Group.Abelianization.lift (quadraticCharacter F E)
        (globalArtinMap F E ι (.ofMul c)).toMul := by
  rw [quadraticIdeleClassCharacter_apply, ← of_ideleClassArtinMap,
    Group.Abelianization.lift_apply_of]

/-- As a homomorphism, the quadratic idele class character is the quadratic sign composed with
the Artin map. -/
theorem coe_quadraticIdeleClassCharacter :
    (quadraticIdeleClassCharacter F E : IdeleClassGroup (𝓞 F) F →* ℤˣ) =
      (quadraticCharacter F E).comp (ideleClassArtinMap F E) :=
  MonoidHom.ext (quadraticIdeleClassCharacter_apply F E)

/-- The kernel of the quadratic character is the idele-class norm group of `E/F`. -/
@[simp]
theorem ker_quadraticIdeleClassCharacter :
    (quadraticIdeleClassCharacter F E : IdeleClassGroup (𝓞 F) F →* ℤˣ).ker =
      (ideleClassNormMap F E : IdeleClassGroup (𝓞 E) E →* IdeleClassGroup (𝓞 F) F).range := by
  rw [coe_quadraticIdeleClassCharacter,
    MonoidHom.ker_comp_of_injective _ _ (quadraticCharacter_injective F E),
    ker_ideleClassArtinMap]

end Artin

/-- The kernel of the quadratic character has index two. -/
@[simp↓]
theorem index_ker_quadraticIdeleClassCharacter :
    (quadraticIdeleClassCharacter F E : IdeleClassGroup (𝓞 F) F →* ℤˣ).ker.index = 2 := by
  have := NumberField.of_module_finite F E
  rw [ker_quadraticIdeleClassCharacter, Subgroup.index_eq_card, card_ideleClassNormQuotient,
    finrank_eq_two]

/-- The quadratic idele class character takes both signs. -/
theorem quadraticIdeleClassCharacter_surjective :
    Function.Surjective (quadraticIdeleClassCharacter F E) := by
  rw [← MonoidHom.coe_ofClass (quadraticIdeleClassCharacter F E), ← MonoidHom.range_eq_top]
  rw [← Subgroup.card_eq_iff_eq_top, ← Subgroup.index_ker,
    index_ker_quadraticIdeleClassCharacter, Nat.card_eq_fintype_card, Fintype.card_units_int]

/-- The quadratic idele class character is nontrivial. -/
@[simp]
theorem quadraticIdeleClassCharacter_ne_one : quadraticIdeleClassCharacter F E ≠ 1 := by
  obtain ⟨c, hc⟩ := quadraticIdeleClassCharacter_surjective F E (-1)
  intro h
  rw [h, FunLike.coe_one, Pi.one_apply] at hc
  exact absurd hc (by decide)

/-- The quadratic idele class character has order two. -/
@[simp]
theorem orderOf_quadraticIdeleClassCharacter :
    orderOf (quadraticIdeleClassCharacter F E) = 2 := by
  refine orderOf_eq_prime (ContinuousMonoidHom.ext fun c ↦ ?_)
    (quadraticIdeleClassCharacter_ne_one F E)
  simp [Int.units_sq]

/-- The Hecke character of `F` obtained by viewing the quadratic signs in `ℂˣ`. -/
def quadraticHeckeCharacter : HeckeCharacter F :=
  ContinuousRep.unitsMapCharacter ℂ (quadraticIdeleClassCharacter F E)

/-- The value of the quadratic Hecke character is the complex image of the sign. -/
@[simp]
theorem quadraticHeckeCharacter_apply (c : IdeleClassGroup (𝓞 F) F) :
    quadraticHeckeCharacter F E c =
      Units.map (Int.castRingHom ℂ).toMonoidHom (quadraticIdeleClassCharacter F E c) := by
  rw [Units.ext_iff, quadraticHeckeCharacter, ContinuousRep.coe_unitsMapCharacter_apply,
    algebraMap_int_eq, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

/-- As a homomorphism, the quadratic Hecke character is the inclusion of the signs in `ℂˣ`
composed with the quadratic idele class character. -/
theorem coe_quadraticHeckeCharacter :
    (quadraticHeckeCharacter F E : IdeleClassGroup (𝓞 F) F →* ℂˣ) =
      (Units.map (Int.castRingHom ℂ).toMonoidHom).comp
        (quadraticIdeleClassCharacter F E : IdeleClassGroup (𝓞 F) F →* ℤˣ) :=
  MonoidHom.ext (quadraticHeckeCharacter_apply F E)

/-- The kernel of the quadratic Hecke character is the idele-class norm group of `E/F`. -/
@[simp]
theorem ker_quadraticHeckeCharacter [NumberField E] :
    (quadraticHeckeCharacter F E : IdeleClassGroup (𝓞 F) F →* ℂˣ).ker =
      (ideleClassNormMap F E : IdeleClassGroup (𝓞 E) E →* IdeleClassGroup (𝓞 F) F).range := by
  rw [coe_quadraticHeckeCharacter,
    MonoidHom.ker_comp_of_injective _ _ (Units.map_injective Int.cast_injective),
    ker_quadraticIdeleClassCharacter]

/-- The kernel of the quadratic Hecke character has index two. -/
@[simp↓]
theorem index_ker_quadraticHeckeCharacter :
    (quadraticHeckeCharacter F E : IdeleClassGroup (𝓞 F) F →* ℂˣ).ker.index = 2 := by
  have := NumberField.of_module_finite F E
  rw [ker_quadraticHeckeCharacter, ← ker_quadraticIdeleClassCharacter,
    index_ker_quadraticIdeleClassCharacter]

/-- The quadratic Hecke character is nontrivial. -/
@[simp]
theorem quadraticHeckeCharacter_ne_one : quadraticHeckeCharacter F E ≠ 1 := by
  intro h
  apply quadraticIdeleClassCharacter_ne_one F E
  refine ContinuousMonoidHom.ext fun c ↦ ?_
  simpa using congrArg Units.val (DFunLike.congr_fun h c)

/-- The quadratic Hecke character has order two. -/
@[simp]
theorem orderOf_quadraticHeckeCharacter : orderOf (quadraticHeckeCharacter F E) = 2 := by
  refine orderOf_eq_prime (ContinuousMonoidHom.ext fun c ↦ ?_) (quadraticHeckeCharacter_ne_one F E)
  rw [pow_apply, quadraticHeckeCharacter_apply, ← map_pow]
  simp [Int.units_sq]

/-- The Hecke character attached to a quadratic extension has finite order. -/
theorem isFiniteOrder_quadraticHeckeCharacter : (quadraticHeckeCharacter F E).IsFiniteOrder :=
  orderOf_pos_iff.mp (by rw [orderOf_quadraticHeckeCharacter]; decide)

end Character

variable {F} (E : Type) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]

section Unramified

variable (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 E)) [Q.IsPrime] [Q.LiesOver v.asIdeal]
  [Algebra.IsUnramifiedAt (𝓞 F) Q] {π : (v.adicCompletion F)ˣ}

/-- At an unramified prime, the order of the sign on any uniformizer is the residue degree. -/
theorem orderOf_quadraticIdeleClassCharacter_ofAdicCompletion_of_isUniformizer
    (hπ : IsUniformizer (v.adicCompletion F) π) :
    orderOf (quadraticIdeleClassCharacter F E (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v π)) =
      Q.inertiaDeg (𝓞 F) := by
  have := NumberField.of_module_finite F E
  rw [quadraticIdeleClassCharacter_apply,
    orderOf_injective _ (quadraticCharacter_injective F E),
    orderOf_ideleClassArtinMap_ofAdicCompletion_of_isUniformizer E v Q hπ]

/-- At an unramified prime a uniformizer has sign `1` exactly when the prime splits. -/
theorem quadraticIdeleClassCharacter_ofAdicCompletion_eq_one_iff_of_isUniformizer
    (hπ : IsUniformizer (v.adicCompletion F) π) :
    quadraticIdeleClassCharacter F E (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v π) = 1 ↔
      Q.inertiaDeg (𝓞 F) = 1 := by
  rw [← orderOf_quadraticIdeleClassCharacter_ofAdicCompletion_of_isUniformizer E v Q hπ,
    orderOf_eq_one_iff]

/-- At an unramified prime a uniformizer has sign `-1` exactly when the prime is inert. -/
theorem quadraticIdeleClassCharacter_ofAdicCompletion_eq_neg_one_iff_of_isUniformizer
    (hπ : IsUniformizer (v.adicCompletion F) π) :
    quadraticIdeleClassCharacter F E (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v π) = -1 ↔
      Q.inertiaDeg (𝓞 F) = 2 := by
  rw [← orderOf_quadraticIdeleClassCharacter_ofAdicCompletion_of_isUniformizer E v Q hπ,
    ← orderOf_units,
    CharP.orderOf_eq_two_iff 0 (by decide), Units.val_eq_neg_one]

end Unramified

variable [NumberField E]

/-- On a prime ideal away from `S`, which contains the ramified primes, the sign of the
ideal-theoretic Artin symbol is the quadratic character at any uniformizer of the prime. -/
theorem quadraticCharacter_artinHomAway_apply_prime (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hur : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      ∀ (Q : Ideal (𝓞 E)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 F) Q)
    {v : HeightOneSpectrum (𝓞 F)} {π : (v.adicCompletion F)ˣ}
    (hπ : IsUniformizer (v.adicCompletion F) π) (I : NumberFieldArithmetic.idealsAway F S)
    (hI : ((I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) =
      (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F)) :
    quadraticCharacter F E
        (NumberFieldArithmetic.artinHomAway algEquiv_commute_of_isAbelianGalois S hur I) =
      quadraticIdeleClassCharacter F E (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v π) := by
  rw [quadraticIdeleClassCharacter_apply,
    ideleClassArtinMap_ofAdicCompletion_eq_artinHomAway E S hur hπ I hI]

end TauCeti.ClassFieldTheory
