/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Karoubi
import TauCeti.CategoryTheory.Idempotents.FunctorExtension

/-!
# The walking idempotent

`CategoryTheory.WalkingIdempotent` is the category with one object and one endomorphism `idem`
besides the identity, with `idem ≫ idem = idem`. Functors out of it are idempotents: an idempotent
`p : X ⟶ X` gives the functor `CategoryTheory.WalkingIdempotent.lift p hp`.

The Karoubi envelope of the walking idempotent is the walking split idempotent: it adds the image of
`idem`. So a category is idempotent complete exactly when every functor out of the walking
idempotent extends, up to isomorphism, to its Karoubi envelope
(`CategoryTheory.isIdempotentComplete_iff_forall_walkingIdempotent`). In this form idempotent
completeness makes sense for quasicategories.

## Main declarations

* `CategoryTheory.WalkingIdempotent`: the walking idempotent.
* `CategoryTheory.WalkingIdempotent.lift`: the functor of an idempotent.
* `CategoryTheory.isIdempotentComplete_iff_forall_walkingIdempotent`: idempotent completeness as an
  extension property.

## References

* J. Lurie, *Higher Topos Theory*, §4.4.5.
-/

public section

universe w v u

namespace CategoryTheory

open Idempotents

/-- The walking idempotent: the category with one object `pt`, whose morphisms are the identity and
an idempotent `WalkingIdempotent.idem`. -/
inductive WalkingIdempotent : Type w
  /-- The object of the walking idempotent. -/
  | pt

namespace WalkingIdempotent

/-- The morphisms of the walking idempotent. -/
inductive Hom : WalkingIdempotent.{w} → WalkingIdempotent.{w} → Type w
  /-- The identity. -/
  | id : Hom pt pt
  /-- The idempotent. -/
  | idem : Hom pt pt

/-- The category structure: `idem` composed with itself is `idem`. -/
instance : SmallCategory WalkingIdempotent.{w} where
  Hom := Hom
  id | pt => .id
  comp
    | .id, g => g
    | .idem, .id => .idem
    | .idem, .idem => .idem
  id_comp := by rintro _ _ (_ | _) <;> rfl
  comp_id := by rintro _ _ (_ | _) <;> rfl
  assoc := by rintro _ _ _ _ (_ | _) (_ | _) (_ | _) <;> rfl

/-- The idempotent of the walking idempotent. -/
def idem : (pt : WalkingIdempotent.{w}) ⟶ pt := Hom.idem

/-- The endomorphism `idem` is idempotent. -/
@[reassoc (attr := simp)]
lemma idem_comp_idem : idem.{w} ≫ idem = idem := (rfl)

/-- The endomorphism `idem` is not the identity. -/
@[simp]
lemma idem_ne_id : idem.{w} ≠ 𝟙 pt := by
  -- Both sides are constructors of `Hom`, by the definitions of `idem` and of the category.
  change Hom.idem ≠ Hom.id
  exact nofun

/-- An endomorphism in the walking idempotent is the identity or `idem`. -/
lemma eq_id_or_eq_idem (f : (pt : WalkingIdempotent.{w}) ⟶ pt) : f = 𝟙 pt ∨ f = idem :=
  match f with
  | .id => .inl rfl
  | .idem => .inr rfl

variable {C : Type u} [Category.{v} C]

/-- The functor out of the walking idempotent given by an idempotent `p` of a category. -/
-- The body is exposed since the type of `lift_map_idem` needs the value on objects.
@[expose]
def lift {X : C} (p : X ⟶ X) (hp : p ≫ p = p) : WalkingIdempotent.{w} ⥤ C where
  obj _ := X
  map
    | .id => 𝟙 X
    | .idem => p
  map_id | pt => rfl
  map_comp := by rintro _ _ _ (_ | _) (_ | _) <;> simp [CategoryStruct.comp, hp]

/-- The functor of an idempotent `p` of `X` has the value `X`. -/
@[simp]
lemma lift_obj {X : C} (p : X ⟶ X) (hp : p ≫ p = p) (x : WalkingIdempotent.{w}) :
    (lift p hp).obj x = X := rfl

/-- The functor of an idempotent `p` sends `idem` to `p`. -/
@[simp]
lemma lift_map_idem {X : C} (p : X ⟶ X) (hp : p ≫ p = p) :
    (lift.{w} p hp).map idem = p := (rfl)

end WalkingIdempotent

namespace Functor

open WalkingIdempotent

variable {C : Type u} [Category.{v} C]

/-- The image of `idem` under a functor is an idempotent. -/
@[reassoc (attr := simp)]
lemma map_idem_comp_map_idem (F : WalkingIdempotent.{w} ⥤ C) :
    F.map idem ≫ F.map idem = F.map idem := by
  rw [← F.map_comp, idem_comp_idem]

/-- Every functor out of the walking idempotent is the functor of the image of `idem`. -/
@[simp]
lemma lift_map_idem_eq_self (F : WalkingIdempotent.{w} ⥤ C) :
    lift (F.map idem) F.map_idem_comp_map_idem = F := by
  refine Functor.hext (fun ⟨⟩ ↦ rfl) ?_
  rintro ⟨⟩ ⟨⟩ f
  obtain rfl | rfl := eq_id_or_eq_idem f
  · exact heq_of_eq ((Functor.map_id _ _).trans (F.map_id _).symm)
  · exact heq_of_eq (lift_map_idem _ _)

end Functor

/-- **Idempotent completeness as an extension property.** A category is idempotent complete exactly
when every functor out of the walking idempotent extends, up to isomorphism, to the Karoubi envelope
of the walking idempotent. -/
theorem isIdempotentComplete_iff_forall_walkingIdempotent {C : Type u} [Category.{v} C] :
    IsIdempotentComplete C ↔ ∀ F : WalkingIdempotent.{w} ⥤ C,
      ∃ G : Karoubi WalkingIdempotent.{w} ⥤ C, Nonempty (toKaroubi _ ⋙ G ≅ F) := by
  refine ⟨fun _ F ↦ ⟨_, ⟨F.toKaroubiCompFunctorExtensionIso⟩⟩, fun h ↦ ⟨fun X p hp ↦ ?_⟩⟩
  obtain ⟨G, ⟨α⟩⟩ := h (WalkingIdempotent.lift p hp)
  -- The object of the Karoubi envelope that splits `idem`, with its inclusion and its projection.
  let P : Karoubi WalkingIdempotent.{w} := ⟨.pt, WalkingIdempotent.idem, by simp⟩
  let i : P ⟶ (toKaroubi _).obj .pt := P.decompId_i
  let r : (toKaroubi _).obj .pt ⟶ P := P.decompId_p
  have hir : i ≫ r = 𝟙 P := P.decompId.symm
  have hri : r ≫ i = (toKaroubi _).map WalkingIdempotent.idem := P.decomp_p.symm
  -- The value of `α` at the object of the walking idempotent.
  let β : G.obj ((toKaroubi _).obj .pt) ≅ X := α.app .pt
  have hβ : G.map ((toKaroubi _).map WalkingIdempotent.idem) ≫ β.hom = β.hom ≫ p :=
    (α.hom.naturality WalkingIdempotent.idem).trans
      (congrArg (β.hom ≫ ·) (WalkingIdempotent.lift_map_idem.{w} p hp))
  exact split_imp_of_iso β _ p hβ ⟨G.obj P, G.map i, G.map r,
    by rw [← G.map_comp, hir, G.map_id], by rw [← G.map_comp, hri]⟩

end CategoryTheory
