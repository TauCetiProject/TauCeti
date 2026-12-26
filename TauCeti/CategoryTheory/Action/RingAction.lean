/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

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
  of `B` given by an additive functor. It is faithful, full or an equivalence when the functor is.

## Main results

* `CategoryTheory.Functor.essImage_mapAction`: for a fully faithful functor `F` and a monoid `G`,
  an object with an action of `G` is in the essential image of `F.mapAction G` exactly when its
  underlying object is in the essential image of `F`.
* `Action.isAdditive_mapAction_obj_iff`: a faithful additive functor reflects additivity.
* `CategoryTheory.Functor.essImage_mapRingAction`: the same description of the essential image for
  the actions of a semiring.
-/

public section

open CategoryTheory

namespace Action

variable (C : Type*) [Category* C] [Preadditive C] (B : Type*) [Semiring B]

/-- An action of the multiplicative monoid of a semiring `B` on an object of a preadditive category
is additive if a sum in `B` acts as the sum of the endomorphisms. -/
@[expose]
def isAdditive : ObjectProperty (Action C B) := fun X ↦ ∀ a b, X.ρ (a + b) = X.ρ a + X.ρ b

variable {C B}

theorem isAdditive_iff {X : Action C B} :
    isAdditive C B X ↔ ∀ a b, X.ρ (a + b) = X.ρ a + X.ρ b := Iff.rfl

/-- The ring homomorphism of an additive action. -/
@[expose]
def ringHom (X : Action C B) (hX : isAdditive C B X) : B →+* End X.V where
  __ := X.ρ
  map_zero' := by simpa using hX 0 0
  map_add' := hX

@[simp]
theorem ringHom_apply (X : Action C B) (hX : isAdditive C B X) (b : B) :
    X.ringHom hX b = X.ρ b := rfl

/-- The action of a semiring given by a ring homomorphism `B →+* End X` is additive. -/
theorem isAdditive_mk {X : C} (ρ : B →+* End X) :
    isAdditive C B { V := X, ρ := (ρ : B →* End X) } := map_add ρ

instance : (isAdditive C B).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX a b := by
    have h (c : B) : (Y.ρ c).asHom = e.inv.hom ≫ (X.ρ c).asHom ≫ e.hom.hom := by
      rw [e.hom.comm, ← Category.assoc, inv_hom_hom, Category.id_comp]
    ext
    simp only [End.add_asHom, h, hX a b, Preadditive.add_comp, Preadditive.comp_add]

variable {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]

/-- An additive functor preserves additive actions. -/
theorem isAdditive_mapAction_obj {X : Action C B} (hX : isAdditive C B X) :
    isAdditive D B ((F.mapAction B).obj X) := fun a b ↦
  End.ext ((congrArg (fun e : End X.V ↦ F.map e.asHom) (hX a b)).trans F.map_add)

/-- A faithful additive functor preserves and reflects additive actions. -/
@[simp]
theorem isAdditive_mapAction_obj_iff [F.Faithful] {X : Action C B} :
    isAdditive D B ((F.mapAction B).obj X) ↔ isAdditive C B X :=
  ⟨fun h a b ↦ End.ext (F.map_injective ((congrArg End.asHom (h a b)).trans F.map_add.symm)),
    isAdditive_mapAction_obj F⟩

end Action

namespace CategoryTheory.Functor

open Action

section Monoid

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) (G : Type*) [Monoid G]

/-- **Transport of actions.** For a fully faithful functor `F`, an object with an action of a monoid
is in the essential image of `F.mapAction G` exactly when its underlying object is in the essential
image of `F`. -/
theorem essImage_mapAction [F.Full] [F.Faithful] :
    (F.mapAction G).essImage = F.essImage.inverseImage (Action.forget D G) := by
  ext Y
  refine ⟨fun ⟨X, ⟨e⟩⟩ ↦ ⟨X.V, ⟨(Action.forget D G).mapIso e⟩⟩, fun ⟨X, ⟨e⟩⟩ ↦ ?_⟩
  replace e : F.obj X ≅ Y.V := e
  let hF := FullyFaithful.ofFullyFaithful F
  refine ⟨{ V := X, ρ := ((hF.mulEquivEnd X).symm.toMonoidHom.comp
    e.symm.conj.toMonoidHom).comp Y.ρ }, ⟨Action.mkIso e fun g ↦ ?_⟩⟩
  have h : F.map (hF.preimage (e.hom ≫ (Y.ρ g).asHom ≫ e.inv)) ≫ e.hom =
      e.hom ≫ (Y.ρ g).asHom := by
    rw [hF.map_preimage, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]
  exact h

end Monoid

section Semiring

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
  ext Y
  refine ⟨fun ⟨X, ⟨e⟩⟩ ↦ ⟨X.obj.V, ⟨((isAdditive D B).ι ⋙ Action.forget D B).mapIso e⟩⟩,
    fun hY ↦ ?_⟩
  obtain ⟨X, ⟨e⟩⟩ : (F.mapAction B).essImage Y.obj := by
    rw [essImage_mapAction]
    exact hY
  have hX : isAdditive C B X := (isAdditive_mapAction_obj_iff F).1
    ((isAdditive D B).prop_of_iso e.symm Y.property)
  exact ⟨⟨X, hX⟩, ⟨(isAdditive D B).isoMk e⟩⟩

/-- An additive equivalence gives an equivalence of the categories of objects with an action of a
semiring. -/
instance [F.IsEquivalence] : (F.mapRingAction B).IsEquivalence where
  essSurj := ⟨fun Y ↦ by
    rw [essImage_mapRingAction]
    exact EssSurj.mem_essImage F _⟩

end Semiring

end CategoryTheory.Functor
