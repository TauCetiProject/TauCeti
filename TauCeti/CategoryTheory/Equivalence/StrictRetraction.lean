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
retraction, `CategoryTheory.Functor.strictInverse`. The normalization chooses the given object
whenever it lies in the image. Mathlib's quasi-inverse `CategoryTheory.Functor.inv` satisfies the
same equation only up to isomorphism.

## Main results

* `CategoryTheory.Functor.strictInverse`: the normalized quasi-inverse.
* `CategoryTheory.Functor.comp_strictInverse`: it is a strict retraction of an equivalence that is
  injective on objects.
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
noncomputable def strictInverseObj (b : B) : A :=
  Function.extend F.obj id F.objPreimage b

/-- The normalized quasi-inverse chooses a preimage at an object in the image of `F`. -/
theorem obj_strictInverseObj_of_exists {b : B} (h : ∃ a, F.obj a = b) :
    F.obj (strictInverseObj F b) = b := by
  unfold strictInverseObj Function.extend
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The counit isomorphism of the normalized quasi-inverse. -/
noncomputable def strictInverseObjIso (b : B) : F.obj (strictInverseObj F b) ≅ b := by
  classical
  exact if h : ∃ a, F.obj a = b then eqToIso (obj_strictInverseObj_of_exists F h)
    else (by
      unfold strictInverseObj Function.extend
      rw [dite_eq_right h]
      exact F.objObjPreimageIso b)

/-- The normalized quasi-inverse is strict on the image. -/
theorem strictInverseObj_obj (hi : Function.Injective F.obj) (a : A) :
    strictInverseObj F (F.obj a) = a :=
  hi.extend_apply id _ a

/-- The normalized counit is an identity at the objects in the image of `F`. -/
theorem strictInverseObjIso_eq_eqToIso {b : B} (h : ∃ a, F.obj a = b) :
    strictInverseObjIso F b = eqToIso (obj_strictInverseObj_of_exists F h) := by
  unfold strictInverseObjIso
  rw [dite_eq_left h]

/-- The normalized counit at the image of an object is the identity. -/
theorem strictInverseObjIso_obj (hi : Function.Injective F.obj) (a : A) :
    strictInverseObjIso F (F.obj a) =
      eqToIso (congrArg F.obj (strictInverseObj_obj F hi a)) :=
  strictInverseObjIso_eq_eqToIso F ⟨a, rfl⟩

end Essentials

section Inverse

variable [F.IsEquivalence]

/-- The normalized quasi-inverse functor. Exposed because its object and map formulas are used
by the strict lifting constructions. -/
@[expose, implicit_reducible]
noncomputable def strictInverse : B ⥤ A where
  obj := strictInverseObj F
  map {b b'} f := F.preimage
    ((strictInverseObjIso F b).hom ≫ f ≫ (strictInverseObjIso F b').inv)
  map_id _ := F.map_injective (by simp)
  map_comp _ _ := F.map_injective (by simp)

/-- The normalized inverse's object map is the chosen object. -/
@[simp] theorem strictInverse_obj (b : B) : (strictInverse F).obj b = strictInverseObj F b := rfl

/-- The normalized quasi-inverse conjugates a morphism by its counit isomorphisms. -/
theorem map_strictInverse_map {b b' : B} (f : b ⟶ b') :
    F.map ((strictInverse F).map f) =
      (strictInverseObjIso F b).hom ≫ f ≫ (strictInverseObjIso F b').inv :=
  F.map_preimage _

/-- The normalized quasi-inverse preserves morphisms in the image, up to their strict
endpoint identifications. -/
theorem comp_strictInverse_map_heq (hi : Function.Injective F.obj)
    {a a' : A} (f : a ⟶ a') : (F ⋙ strictInverse F).map f ≍ f := by
  apply heq_of_map_heq_of_faithful F
    (strictInverseObj_obj F hi a) (strictInverseObj_obj F hi a')
  apply (conj_eqToHom_iff_heq _ _
    (congrArg F.obj (strictInverseObj_obj F hi a))
    (congrArg F.obj (strictInverseObj_obj F hi a'))).1
  rw [← Category.assoc]
  refine (comp_eqToHom_iff (congrArg F.obj (strictInverseObj_obj F hi a'))
    (F.map ((F ⋙ strictInverse F).map f))
    (eqToHom (congrArg F.obj (strictInverseObj_obj F hi a)) ≫
      F.map f)).1 ?_
  have hn : F.map ((F ⋙ strictInverse F).map f) =
      (strictInverseObjIso F (F.obj a)).hom ≫ F.map f ≫
        (strictInverseObjIso F (F.obj a')).inv := by
    simpa only [Functor.comp_map] using map_strictInverse_map F (F.map f)
  rw [← Category.assoc] at hn
  have hn' := (Iso.eq_comp_inv (strictInverseObjIso F (F.obj a'))
    (f := (strictInverseObjIso F (F.obj a)).hom ≫ F.map f)
    (g := F.map ((F ⋙ strictInverse F).map f))).1 hn
  rw [strictInverseObjIso_obj F hi a, strictInverseObjIso_obj F hi a'] at hn'
  exact hn'

/-- The normalized quasi-inverse is strictly a retraction of `F`. -/
theorem comp_strictInverse (hi : Function.Injective F.obj) :
    F ⋙ strictInverse F = 𝟭 A := by
  apply Functor.hext (fun a ↦ strictInverseObj_obj F hi a)
  intro a a' f
  exact comp_strictInverse_map_heq F hi f

end Inverse

end CategoryTheory.Functor
