/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Equivalence
public import TauCeti.CategoryTheory.EqToHom

/-!
# Strict retractions of equivalences injective on objects

An equivalence that is injective on objects has a normalized quasi-inverse that is a strict
retraction. The normalization chooses the given object whenever it lies in the image.
-/

public section

universe v₁ v₂ u₁ u₂

open CategoryTheory

namespace CategoryTheory.Functor

variable {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B]
  (F : A ⥤ B)

section Essentials

variable [F.EssSurj]

/-- A quasi-inverse object, strictly normalized on the image of `F`. -/
noncomputable def inverseObj (b : B) : A :=
  Function.extend F.obj id F.objPreimage b

/-- The normalized quasi-inverse chooses a preimage at an object in the image of `F`. -/
theorem inverseObj_eq_of_exists {b : B} (h : ∃ a, F.obj a = b) :
    F.obj (inverseObj F b) = b := by
  unfold inverseObj Function.extend
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The counit isomorphism of the normalized quasi-inverse. -/
noncomputable def inverseObjIso (b : B) : F.obj (inverseObj F b) ≅ b := by
  classical
  exact if h : ∃ a, F.obj a = b then eqToIso (inverseObj_eq_of_exists F h)
    else (by
      unfold inverseObj Function.extend
      rw [dite_eq_right h]
      exact F.objObjPreimageIso b)

/-- The normalized quasi-inverse is strict on the image. -/
theorem inverseObj_inclusion (hi : Function.Injective F.obj) (a : A) :
    inverseObj F (F.obj a) = a :=
  hi.extend_apply id _ a

/-- The normalized counit is an identity at the objects in the image of `F`. -/
theorem inverseObjIso_eq_eqToIso {b : B} (h : ∃ a, F.obj a = b) :
    inverseObjIso F b = eqToIso (inverseObj_eq_of_exists F h) := by
  unfold inverseObjIso
  rw [dite_eq_left h]

/-- The normalized counit at the image of an object is the identity. -/
theorem inverseObjIso_inclusion (hi : Function.Injective F.obj) (a : A) :
    inverseObjIso F (F.obj a) =
      eqToIso (congrArg F.obj (inverseObj_inclusion F hi a)) :=
  inverseObjIso_eq_eqToIso F ⟨a, rfl⟩

end Essentials

section Inverse

variable [F.IsEquivalence]

/-- The normalized quasi-inverse functor. Exposed because its object and map formulas are used
by the strict lifting constructions. -/
@[expose, implicit_reducible]
noncomputable def inverse : B ⥤ A where
  obj := inverseObj F
  map {b b'} f := F.preimage
    ((inverseObjIso F b).hom ≫ f ≫ (inverseObjIso F b').inv)
  map_id _ := F.map_injective (by simp)
  map_comp _ _ := F.map_injective (by simp)

/-- The normalized inverse's object map is the chosen object. -/
@[simp] theorem inverse_obj_apply (b : B) : (inverse F).obj b = inverseObj F b := rfl

/-- The normalized quasi-inverse conjugates a morphism by its counit isomorphisms. -/
theorem map_inverse_map {b b' : B} (f : b ⟶ b') :
    F.map ((inverse F).map f) =
      (inverseObjIso F b).hom ≫ f ≫ (inverseObjIso F b').inv :=
  F.map_preimage _

/-- The normalized quasi-inverse preserves morphisms in the image, up to their strict
endpoint identifications. -/
theorem inverse_map_inclusion (hi : Function.Injective F.obj)
    {a a' : A} (f : a ⟶ a') : (F ⋙ inverse F).map f ≍ f := by
  apply heq_of_map_heq_of_faithful F
    (inverseObj_inclusion F hi a) (inverseObj_inclusion F hi a')
  apply (conj_eqToHom_iff_heq _ _
    (congrArg F.obj (inverseObj_inclusion F hi a))
    (congrArg F.obj (inverseObj_inclusion F hi a'))).1
  rw [← Category.assoc]
  refine (comp_eqToHom_iff (congrArg F.obj (inverseObj_inclusion F hi a'))
    (F.map ((F ⋙ inverse F).map f))
    (eqToHom (congrArg F.obj (inverseObj_inclusion F hi a)) ≫
      F.map f)).1 ?_
  have hn : F.map ((F ⋙ inverse F).map f) =
      (inverseObjIso F (F.obj a)).hom ≫ F.map f ≫
        (inverseObjIso F (F.obj a')).inv := by
    simpa only [Functor.comp_map] using map_inverse_map F (F.map f)
  rw [← Category.assoc] at hn
  have hn' := (Iso.eq_comp_inv (inverseObjIso F (F.obj a'))
    (f := (inverseObjIso F (F.obj a)).hom ≫ F.map f)
    (g := F.map ((F ⋙ inverse F).map f))).1 hn
  rw [inverseObjIso_inclusion F hi a, inverseObjIso_inclusion F hi a'] at hn'
  exact hn'

/-- The normalized quasi-inverse is strictly a retraction of `F`. -/
theorem inverse_comp_inclusion (hi : Function.Injective F.obj) :
    F ⋙ inverse F = 𝟭 A := by
  apply Functor.hext (fun a ↦ inverseObj_inclusion F hi a)
  intro a a' f
  exact inverse_map_inclusion F hi f

end Inverse

end CategoryTheory.Functor
