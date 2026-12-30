/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Equivalence
public import TauCeti.CategoryTheory.Functor.LiftFaithful

/-!
# Strict retractions of equivalences injective on objects

Every equivalence `F : A ⥤ B` has a normalized quasi-inverse `CategoryTheory.Functor.strictInverse`.
At an object `b` in the image of `F` it chooses an object `a` with `F.obj a = b`, and the counit
there is the identity, up to this equation; elsewhere it uses `CategoryTheory.Functor.objPreimage`.
If `F` is injective on objects, the normalized quasi-inverse is a strict retraction of `F`.
Mathlib's quasi-inverse `CategoryTheory.Functor.inv` satisfies the same equation only up to
isomorphism.

## Main results

* `CategoryTheory.Functor.strictInverse`: the normalized quasi-inverse.
* `CategoryTheory.Functor.strictInverseCompIso`: its composite with the equivalence is isomorphic to
  the identity.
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

/-- An object whose image under `F` is isomorphic to `b`. If `b` is in the image of `F`, it is an
object with image `b`. -/
noncomputable def strictInverseObj (b : B) : A :=
  Function.extend F.obj id F.objPreimage b

/-- At an object in the image of `F` the normalized quasi-inverse chooses a preimage. -/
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

/-- If `F` is injective on objects, the normalized quasi-inverse sends `F.obj a` to `a`. -/
theorem strictInverseObj_obj (hi : Function.Injective F.obj) (a : A) :
    strictInverseObj F (F.obj a) = a :=
  hi.extend_apply id _ a

/-- At an object in the image of `F` the normalized counit is the identity, up to the identification
of the endpoints. -/
theorem strictInverseObjIso_eq_eqToIso {b : B} (h : ∃ a, F.obj a = b) :
    strictInverseObjIso F b = eqToIso (obj_strictInverseObj_of_exists F h) := by
  unfold strictInverseObjIso
  rw [dite_eq_left h]

/-- If `F` is injective on objects, the normalized counit at `F.obj a` is the identity, up to the
identification of the endpoints. -/
theorem strictInverseObjIso_obj (hi : Function.Injective F.obj) (a : A) :
    strictInverseObjIso F (F.obj a) =
      eqToIso (congrArg F.obj (strictInverseObj_obj F hi a)) :=
  strictInverseObjIso_eq_eqToIso F ⟨a, rfl⟩

end Essentials

section Inverse

variable [F.IsEquivalence]

/-- The normalized quasi-inverse functor: the lift of the identity along `F` with the normalized
objects. The definition is exposed because the types of the statements about its values on morphisms
use that its value at `b` is `strictInverseObj F b`. -/
@[expose, implicit_reducible]
noncomputable def strictInverse : B ⥤ A :=
  liftOfFaithful (𝟭 B) F (strictInverseObj F) (strictInverseObjIso F) fun _ _ _ ↦
    F.map_surjective _

/-- The normalized inverse's object map is the chosen object. -/
@[simp] theorem strictInverse_obj (b : B) : (strictInverse F).obj b = strictInverseObj F b := rfl

/-- The normalized quasi-inverse conjugates a morphism by its counit isomorphisms. It is
also a simp rule before subterms, since `strictInverse_obj` changes the type of its left side. -/
@[simp, simp↓] theorem map_strictInverse_map {b b' : B} (f : b ⟶ b') :
    F.map ((strictInverse F).map f) =
      (strictInverseObjIso F b).hom ≫ f ≫ (strictInverseObjIso F b').inv :=
  map_liftOfFaithful_map (𝟭 B) F _ _ _ f

/-- The normalized quasi-inverse followed by `F` is isomorphic to the identity, by the normalized
counit. -/
noncomputable def strictInverseCompIso : strictInverse F ⋙ F ≅ 𝟭 B :=
  liftOfFaithfulCompIso (𝟭 B) F _ _ _

@[simp] theorem strictInverseCompIso_hom_app (b : B) :
    (strictInverseCompIso F).hom.app b = (strictInverseObjIso F b).hom :=
  liftOfFaithfulCompIso_hom_app ..

@[simp] theorem strictInverseCompIso_inv_app (b : B) :
    (strictInverseCompIso F).inv.app b = (strictInverseObjIso F b).inv :=
  liftOfFaithfulCompIso_inv_app ..

/-- The normalized quasi-inverse is an equivalence of categories. -/
instance isEquivalence_strictInverse : (strictInverse F).IsEquivalence :=
  have := isEquivalence_of_iso (strictInverseCompIso F).symm
  isEquivalence_of_comp_right _ F

/-- If `F` is injective on objects, the normalized quasi-inverse sends `F.map f` to `f`, up to the
identifications of the endpoints. -/
theorem strictInverse_map_map (hi : Function.Injective F.obj) {a a' : A} (f : a ⟶ a') :
    (strictInverse F).map (F.map f) =
      eqToHom (strictInverseObj_obj F hi a) ≫ f ≫ eqToHom (strictInverseObj_obj F hi a').symm :=
  liftOfFaithful_map_eq _ _ _ _ _ (by simp [strictInverseObjIso_obj F hi, eqToHom_map])

/-- If `F` is injective on objects, the normalized quasi-inverse is a strict retraction of `F`. -/
theorem comp_strictInverse (hi : Function.Injective F.obj) :
    F ⋙ strictInverse F = 𝟭 A :=
  Functor.ext (strictInverseObj_obj F hi) fun _ _ f ↦ strictInverse_map_map F hi f

end Inverse

end CategoryTheory.Functor
