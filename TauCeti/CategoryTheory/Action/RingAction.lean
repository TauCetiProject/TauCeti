/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import TauCeti.CategoryTheory.Action.EssentialImage
import TauCeti.CategoryTheory.Equivalence.FullSubcategory

/-!
# Objects with an action of a ring

Let `B` be a semiring and `C` a preadditive category. An object of `C` with an action of `B` is an
object `X` with a ring homomorphism `B →+* End X`. It is an action of the multiplicative monoid of
`B`, that is, an object of `Action C B`, which is compatible with the addition. So the objects with
an action of `B` form a full subcategory of `Action C B`.

An additive functor `F` transports the actions of `B`. If `F` is fully faithful, then each action
of `B` on `F.obj X` comes from a unique action on `X`. So an equivalence of additive categories
extends to an equivalence of the categories of objects with an action of `B`. For example, an
equivalence between Galois representations over `ℤ_p` and modules with a semilinear structure gives
the equivalence for coefficients in a finite `ℤ_p`-algebra `B`.

## Main definitions

* `Action.isAdditive`: the property that an action of the multiplicative monoid of `B` is additive.
* `Action.ringHom`: the ring homomorphism `B →+* End X` of an additive action.
* `CategoryTheory.Functor.mapRingAction`: the functor between categories of objects with an action
  of `B` given by an additive functor. It is faithful when the functor is faithful, full when the
  functor is fully faithful, and an equivalence when the functor is an equivalence.

* `CategoryTheory.Equivalence.mapRingAction`: the equivalence given by an additive equivalence `E`,
  with inverse `E.inverse.mapRingAction B`.

## Main results

* `Action.isAdditive_mapAction_obj_iff`: a faithful additive functor reflects additivity.
* `CategoryTheory.Functor.essImage_mapRingAction`: for a fully faithful additive functor `F`, an
  object with an action of `B` is in the essential image of `F.mapRingAction B` exactly when its
  underlying object is in the essential image of `F`.
-/

public section

open CategoryTheory

namespace Action

variable (C : Type*) [Category* C] [Preadditive C] (B : Type*) [Semiring B]

/-- An action of the multiplicative monoid of a semiring `B` on an object of a preadditive category
is additive if a sum in `B` acts as the sum of the endomorphisms. -/
def isAdditive : ObjectProperty (Action C B) := fun X ↦ ∀ a b, X.ρ (a + b) = X.ρ a + X.ρ b

variable {C B}

theorem isAdditive_iff {X : Action C B} :
    isAdditive C B X ↔ ∀ a b, X.ρ (a + b) = X.ρ a + X.ρ b := (Iff.rfl)

/-- The ring homomorphism of an additive action. -/
def ringHom (X : Action C B) (hX : isAdditive C B X) : B →+* End X.V :=
  .mk' X.ρ hX

@[simp]
theorem ringHom_apply (X : Action C B) (hX : isAdditive C B X) (b : B) :
    X.ringHom hX b = X.ρ b := (rfl)

/-- The action of a semiring given by a ring homomorphism `B →+* End X` is additive. -/
theorem isAdditive_mk {X : C} (ρ : B →+* End X) :
    isAdditive C B { V := X, ρ := (ρ : B →* End X) } := map_add ρ

/-- The ring homomorphism of the action given by `ρ : B →+* End X` is `ρ`. -/
@[simp]
theorem ringHom_mk {X : C} (ρ : B →+* End X) :
    ringHom { V := X, ρ := (ρ : B →* End X) } (isAdditive_mk ρ) = ρ :=
  RingHom.ext fun b ↦ ringHom_apply _ (isAdditive_mk ρ) b

instance : (isAdditive C B).IsClosedUnderIsomorphisms where
  of_iso e hX a b := by
    ext
    simp [Iso.conj_ρ e, hX a b, Iso.conj_apply_asHom]

variable {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]

/-- An additive functor preserves additive actions. -/
theorem isAdditive_mapAction_obj {X : Action C B} (hX : isAdditive C B X) :
    isAdditive D B ((F.mapAction B).obj X) := fun a b ↦ by
  ext
  simp [Functor.mapAction_obj_ρ_apply_asHom, hX a b, F.map_add]

/-- A faithful additive functor preserves and reflects additive actions. -/
@[simp]
theorem isAdditive_mapAction_obj_iff [F.Faithful] {X : Action C B} :
    isAdditive D B ((F.mapAction B).obj X) ↔ isAdditive C B X :=
  ⟨fun h a b ↦ by
    ext
    apply F.map_injective
    simpa [Functor.mapAction_obj_ρ_apply_asHom, F.map_add] using congrArg End.asHom (h a b),
    isAdditive_mapAction_obj F⟩

end Action

namespace CategoryTheory.Functor

open Action

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] (F : C ⥤ D)
  [F.Additive] (B : Type*) [Semiring B]

/-- The functor between the categories of objects with an action of the semiring `B` which is given
by an additive functor. -/
@[expose]
def mapRingAction : (isAdditive C B).FullSubcategory ⥤ (isAdditive D B).FullSubcategory :=
  (isAdditive D B).lift ((isAdditive C B).ι ⋙ F.mapAction B)
    fun X ↦ isAdditive_mapAction_obj F X.property

@[simp]
theorem mapRingAction_obj_obj (X : (isAdditive C B).FullSubcategory) :
    ((F.mapRingAction B).obj X).obj = (F.mapAction B).obj X.obj := rfl

@[simp]
theorem mapRingAction_map_hom {X Y : (isAdditive C B).FullSubcategory} (f : X ⟶ Y) :
    ((F.mapRingAction B).map f).hom = (F.mapAction B).map f.hom := rfl

instance [F.Faithful] : (F.mapRingAction B).Faithful :=
  inferInstanceAs ((isAdditive D B).lift _ _).Faithful

instance [F.Full] [F.Faithful] : (F.mapRingAction B).Full :=
  inferInstanceAs ((isAdditive D B).lift _ _).Full

/-- **Transport of ring actions.** For a fully faithful additive functor `F`, an object with an
action of a semiring is in the essential image of `F.mapRingAction B` exactly when its underlying
object is in the essential image of `F`. -/
theorem essImage_mapRingAction [F.Full] [F.Faithful] :
    (F.mapRingAction B).essImage =
      F.essImage.inverseImage ((isAdditive D B).ι ⋙ Action.forget D B) := by
  have h : isAdditive C B = (isAdditive D B).inverseImage (F.mapAction B) := by
    ext X
    exact (isAdditive_mapAction_obj_iff F).symm
  rw [mapRingAction, ObjectProperty.essImage_lift, essImage_ι_comp, h,
    ObjectProperty.map_inverseImage, essImage_mapAction]
  ext Y
  exact and_iff_right Y.property

/-- An additive equivalence gives an equivalence of the categories of objects with an action of a
semiring. -/
instance [F.IsEquivalence] : (F.mapRingAction B).IsEquivalence where
  essSurj := ⟨fun Y ↦ by
    rw [essImage_mapRingAction]
    exact EssSurj.mem_essImage F _⟩

end CategoryTheory.Functor

namespace CategoryTheory.Equivalence

open Action

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] (E : C ≌ D)
  [E.functor.Additive] (B : Type*) [Semiring B]

/-- **An additive equivalence transports ring actions.** The equivalence of the categories of
objects with an action of a semiring `B`. Its inverse is given by the inverse of `E`, and its
unit and counit are the ones of `E` on the underlying objects. -/
-- Exposed: the statements about the unit and the counit need the functor and the inverse.
@[expose]
def mapRingAction : (isAdditive C B).FullSubcategory ≌ (isAdditive D B).FullSubcategory :=
  (E.mapAction B).congrFullSubcategory (P := isAdditive C B) (Q := isAdditive D B) <| by
    ext X
    exact isAdditive_mapAction_obj_iff E.functor

@[simp]
theorem mapRingAction_functor : (E.mapRingAction B).functor = E.functor.mapRingAction B := (rfl)

@[simp]
theorem mapRingAction_inverse : (E.mapRingAction B).inverse = E.inverse.mapRingAction B := (rfl)

@[simp]
theorem mapRingAction_unitIso_hom_app_hom_hom (X : (isAdditive C B).FullSubcategory) :
    ((E.mapRingAction B).unitIso.hom.app X).hom.hom = E.unitIso.hom.app X.obj.V := by
  have h : ((E.mapAction B).unitIso.hom.app X.obj).hom = E.unitIso.hom.app X.obj.V := by
    simp [CategoryTheory.Equivalence.mapAction]
  exact (congrArg Action.Hom.hom
    ((E.mapAction B).congrFullSubcategory_unitIso_hom_app_hom _ X)).trans h

@[simp]
theorem mapRingAction_unitIso_inv_app_hom_hom (X : (isAdditive C B).FullSubcategory) :
    ((E.mapRingAction B).unitIso.inv.app X).hom.hom = E.unitIso.inv.app X.obj.V := by
  have h : ((E.mapAction B).unitIso.inv.app X.obj).hom = E.unitIso.inv.app X.obj.V := by
    simp [CategoryTheory.Equivalence.mapAction]
  exact (congrArg Action.Hom.hom
    ((E.mapAction B).congrFullSubcategory_unitIso_inv_app_hom _ X)).trans h

@[simp]
theorem mapRingAction_counitIso_hom_app_hom_hom (Y : (isAdditive D B).FullSubcategory) :
    ((E.mapRingAction B).counitIso.hom.app Y).hom.hom = E.counitIso.hom.app Y.obj.V := by
  have h : ((E.mapAction B).counitIso.hom.app Y.obj).hom = E.counitIso.hom.app Y.obj.V := by
    simp [CategoryTheory.Equivalence.mapAction]
  exact (congrArg Action.Hom.hom
    ((E.mapAction B).congrFullSubcategory_counitIso_hom_app_hom _ Y)).trans h

@[simp]
theorem mapRingAction_counitIso_inv_app_hom_hom (Y : (isAdditive D B).FullSubcategory) :
    ((E.mapRingAction B).counitIso.inv.app Y).hom.hom = E.counitIso.inv.app Y.obj.V := by
  have h : ((E.mapAction B).counitIso.inv.app Y.obj).hom = E.counitIso.inv.app Y.obj.V := by
    simp [CategoryTheory.Equivalence.mapAction]
  exact (congrArg Action.Hom.hom
    ((E.mapAction B).congrFullSubcategory_counitIso_inv_app_hom _ Y)).trans h

end CategoryTheory.Equivalence
