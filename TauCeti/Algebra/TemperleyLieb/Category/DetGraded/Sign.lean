/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.DetGraded
public import TauCeti.Algebra.TemperleyLieb.Category.Sign
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The sign functor of the determinant-graded Temperley–Lieb category

For `δ + δ' = 0`, the determinant-graded Temperley–Lieb categories `TLDetCat R δ` and
`TLDetCat R δ'` are equivalent by the functor that is the identity on objects and multiplies each
diagram by its sign (`TauCeti.TLDetCat.signEquivalenceOfAddEqZero`). It fixes the cups and negates
the caps, and the functors that forget the power of the determinant carry it to
`TauCeti.TLCat.signFunctorOfAddEqZero`.

It preserves tensor products of morphisms only up to sign. As a functor to the category with its
associator twisted by the parity it is monoidal, see
`TauCeti.TLDetCat.signTwistFunctorOfAddEqZero`.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.TLDetCat

universe u

variable {R : Type u} [CommRing R] {δ δ' : R} (h : δ + δ' = 0)

/-- **The sign functor** of the determinant-graded Temperley–Lieb category, for `δ + δ' = 0`: the
identity on objects, and multiplication by the sign on diagrams.

The definition is exposed because the statements about its values use that it is the identity on
objects. -/
@[expose]
noncomputable def signFunctorOfAddEqZero : TLDetCat R δ ⥤ TLDetCat R δ' :=
  (isDetGraded R δ').lift
    ((isDetGraded R δ).ι ⋙ HomogeneousObject.mapFunctor ℤ (TLCat.signFunctorOfAddEqZero h))
    fun X => isDetGraded_iff.mpr ((isDetGraded_iff (X := X.obj)).mp X.property)

@[simp]
theorem signFunctorOfAddEqZero_obj_mk (n : ℕ) (a : ℤ) :
    (signFunctorOfAddEqZero h).obj (mk n a) = mk n a := (rfl)

@[simp]
theorem strands_signFunctorOfAddEqZero_obj (X : TLDetCat R δ) :
    ((signFunctorOfAddEqZero h).obj X).strands = X.strands := (rfl)

@[simp]
theorem detExponent_signFunctorOfAddEqZero_obj (X : TLDetCat R δ) :
    ((signFunctorOfAddEqZero h).obj X).detExponent = X.detExponent := by
  rw [← mk_strands_detExponent X, signFunctorOfAddEqZero_obj_mk, detExponent_mk, detExponent_mk]

/-- The sign functor preserves the unit object. -/
@[simp]
theorem signFunctorOfAddEqZero_obj_tensorUnit :
    (signFunctorOfAddEqZero h).obj (𝟙_ (TLDetCat R δ)) = 𝟙_ (TLDetCat R δ') := rfl

/-- The sign functor preserves tensor products of objects. -/
@[simp]
theorem signFunctorOfAddEqZero_obj_tensorObj (X Y : TLDetCat R δ) :
    (signFunctorOfAddEqZero h).obj (X ⊗ Y) =
      (signFunctorOfAddEqZero h).obj X ⊗ (signFunctorOfAddEqZero h).obj Y := rfl

/-- On the underlying morphisms the sign functor is that of the Temperley–Lieb category. -/
@[simp]
theorem signFunctorOfAddEqZero_map_hom_hom {X Y : TLDetCat R δ} (f : X ⟶ Y) :
    ((signFunctorOfAddEqZero h).map f).hom.hom =
      (TLCat.signFunctorOfAddEqZero h).map f.hom.hom := (rfl)

/-- The sign functors commute with the functors that forget the power of the determinant. -/
theorem signFunctorOfAddEqZero_comp_forget :
    signFunctorOfAddEqZero h ⋙ forget R δ' = forget R δ ⋙ TLCat.signFunctorOfAddEqZero h := (rfl)

instance : (signFunctorOfAddEqZero h).Additive := by
  unfold signFunctorOfAddEqZero
  infer_instance

instance : (signFunctorOfAddEqZero h).Linear R := by
  unfold signFunctorOfAddEqZero
  infer_instance

/-- The sign functor preserves the cups. -/
@[simp]
theorem signFunctorOfAddEqZero_map_cup (a : ℤ) :
    (signFunctorOfAddEqZero h).map (cup a) = cup a :=
  (forget R δ').map_injective <|
    (congrArg (TLCat.signFunctorOfAddEqZero h).map (cup_hom_hom a)).trans <|
      (TLCat.signFunctorOfAddEqZero_map_cup h).trans (cup_hom_hom a).symm

/-- The sign functor sends each cap to its negative. -/
@[simp]
theorem signFunctorOfAddEqZero_map_cap (a : ℤ) :
    (signFunctorOfAddEqZero h).map (cap a) = -cap a :=
  (forget R δ').map_injective <|
    (congrArg (TLCat.signFunctorOfAddEqZero h).map (cap_hom_hom a)).trans <|
      (TLCat.signFunctorOfAddEqZero_map_cap h).trans (congrArg Neg.neg (cap_hom_hom a)).symm

/-- The sign functors at `δ` and at `δ'` are inverse to each other on objects. -/
@[simp]
theorem signFunctorOfAddEqZero_obj_signFunctorOfAddEqZero_obj (X : TLDetCat R δ) :
    (signFunctorOfAddEqZero ((add_comm δ' δ).trans h)).obj ((signFunctorOfAddEqZero h).obj X) = X :=
  rfl

/-- The sign functors at `δ` and at `δ'` are inverse to each other. -/
@[simp]
theorem signFunctorOfAddEqZero_map_signFunctorOfAddEqZero_map {X Y : TLDetCat R δ} (f : X ⟶ Y) :
    (signFunctorOfAddEqZero ((add_comm δ' δ).trans h)).map
      ((signFunctorOfAddEqZero h).map f) = f :=
  (forget R δ).map_injective <|
    TLCat.signFunctorOfAddEqZero_map_signFunctorOfAddEqZero_map h f.hom.hom

/-- **The determinant-graded Temperley–Lieb categories at opposite loop values are equivalent**, by
the sign functors.

The definition is exposed because the statements about the components of the unit and the counit use
that both functors are the identity on objects. -/
@[expose, simps functor inverse]
noncomputable def signEquivalenceOfAddEqZero : TLDetCat R δ ≌ TLDetCat R δ' where
  functor := signFunctorOfAddEqZero h
  inverse := signFunctorOfAddEqZero ((add_comm δ' δ).trans h)
  -- The forgetful functors send the three equations to those of the equivalence for `TLCat`, by
  -- definition.
  unitIso := NatIso.ofComponents (fun X => Iso.refl X) fun f => (forget R δ).map_injective <|
    (TLCat.signEquivalenceOfAddEqZero h).unitIso.hom.naturality f.hom.hom
  counitIso := NatIso.ofComponents (fun X => Iso.refl X) fun f => (forget R δ').map_injective <|
    (TLCat.signEquivalenceOfAddEqZero h).counitIso.hom.naturality f.hom.hom
  functor_unitIso_comp X := (forget R δ').map_injective <|
    (TLCat.signEquivalenceOfAddEqZero h).functor_unitIso_comp X.obj.obj

@[simp]
theorem signEquivalenceOfAddEqZero_unitIso_hom_app (X : TLDetCat R δ) :
    (signEquivalenceOfAddEqZero h).unitIso.hom.app X = 𝟙 X := (rfl)

@[simp]
theorem signEquivalenceOfAddEqZero_unitIso_inv_app (X : TLDetCat R δ) :
    (signEquivalenceOfAddEqZero h).unitIso.inv.app X = 𝟙 X := (rfl)

@[simp]
theorem signEquivalenceOfAddEqZero_counitIso_hom_app (X : TLDetCat R δ') :
    (signEquivalenceOfAddEqZero h).counitIso.hom.app X = 𝟙 X := (rfl)

@[simp]
theorem signEquivalenceOfAddEqZero_counitIso_inv_app (X : TLDetCat R δ') :
    (signEquivalenceOfAddEqZero h).counitIso.inv.app X = 𝟙 X := (rfl)

instance : (signFunctorOfAddEqZero h).IsEquivalence :=
  (signEquivalenceOfAddEqZero h).isEquivalence_functor

end TauCeti.TLDetCat
