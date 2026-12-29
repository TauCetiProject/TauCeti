/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import TauCeti.CategoryTheory.Monoidal.Mod.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Rigid.Projective

/-!
# Free right modules on projective objects

The essential image of the free right module construction on projective objects is closed
under the action of projective actors.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction TauCeti

namespace CategoryTheory.Mod

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]

attribute [local instance] rightModLeftAction

/-- The property of being isomorphic to a free right module on a projective object. -/
abbrev freeOnProjective : ObjectProperty (Mod Cᴹᵒᵖ (mop A)) :=
  (isProjective C).map (actionRight C (regular (mop A)))

/-- A free-on-projective witness consists of a projective object and a module isomorphism. -/
theorem freeOnProjective_iff (M : Mod Cᴹᵒᵖ (mop A)) :
    freeOnProjective M ↔ ∃ P : C, Projective P ∧ Nonempty (P ⊙ₗ regular (mop A) ≅ M) :=
  ObjectProperty.prop_map_iff _ _ M

/-- The free right module on a projective object satisfies `freeOnProjective`. -/
theorem freeOnProjective_free (P : C) [Projective P] :
    freeOnProjective (P ⊙ₗ regular (mop A)) :=
  (isProjective C).prop_map_obj _ (inferInstance : Projective P)

/-- Acting by a projective object on the free-on-projective full subcategory. -/
@[expose]
def freeOnProjectiveAction [RightRigidCategory C] (U : C) [Projective U] :
    (freeOnProjective (A := A)).FullSubcategory ⥤ (freeOnProjective (A := A)).FullSubcategory :=
  (freeOnProjective (A := A)).lift ((freeOnProjective (A := A)).ι ⋙ actionLeft _ U) fun M ↦ by
    obtain ⟨P, _, ⟨e⟩⟩ := (freeOnProjective_iff M.obj).mp M.property
    exact (freeOnProjective_iff _).mpr
      ⟨U ⊗ P, projective_tensorObj_left U P,
        ⟨actionAssocIso U P (regular (mop A)) ≪≫ (actionLeft _ U).mapIso e⟩⟩

/-- The underlying object is the native action on the underlying free-on-projective module. -/
@[simp]
theorem freeOnProjectiveAction_obj_obj [RightRigidCategory C] (U : C) [Projective U]
    (M : (freeOnProjective (A := A)).FullSubcategory) :
    ((freeOnProjectiveAction U).obj M).obj = U ⊙ₗ M.obj :=
  rfl

/-- The underlying morphism is the native action on the underlying module morphism. -/
@[simp]
theorem freeOnProjectiveAction_map_hom [RightRigidCategory C] (U : C) [Projective U]
    {M N : (freeOnProjective (A := A)).FullSubcategory} (f : M ⟶ N) :
    ((freeOnProjectiveAction U).map f).hom = U ⊴ₗ f.hom :=
  rfl

/-- The free-on-projective corestriction preserves addition. -/
instance [Preadditive C] [MonoidalPreadditive C] [RightRigidCategory C] (U : C) [Projective U] :
    (freeOnProjectiveAction (A := A) U).Additive where
  map_add := by
    intro M N f g
    apply ObjectProperty.hom_ext
    let := additive_actionLeft_rightModLeftAction A U
    exact (actionLeft _ U).map_add

end CategoryTheory.Mod
