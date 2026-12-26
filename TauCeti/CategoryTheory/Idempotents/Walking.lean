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
* `CategoryTheory.WalkingIdempotent.splitObj`, `CategoryTheory.WalkingIdempotent.idemHom`: the two
  objects of the walking split idempotent, and the morphism between two objects given by `idem`.
* `CategoryTheory.WalkingIdempotent.eq_idemHom_or_eq_eqToHom`: every morphism of the walking split
  idempotent is of this form or an identity.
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

/-! ### The walking split idempotent -/

/-- The two objects of the walking split idempotent: `true` is the object of the walking idempotent
and `false` is the image of `idem`. -/
def splitObj (b : Bool) : Karoubi WalkingIdempotent.{w} :=
  ⟨.pt, if b then 𝟙 _ else idem, by cases b <;> simp⟩

/-- The object `splitObj true` is the object of the walking idempotent in its Karoubi envelope. -/
lemma splitObj_true : splitObj.{w} true = (toKaroubi _).obj .pt := (rfl)

/-- The object `splitObj false` is the image of `idem`. -/
lemma splitObj_false : splitObj.{w} false = ⟨.pt, idem, idem_comp_idem⟩ := (rfl)

/-- The morphism between two objects of the walking split idempotent that is given by `idem`. -/
def idemHom : ∀ x y : Karoubi WalkingIdempotent.{w}, x ⟶ y
  | ⟨.pt, p, _⟩, ⟨.pt, q, _⟩ => ⟨idem, by
      obtain rfl | rfl := eq_id_or_eq_idem p <;> obtain rfl | rfl := eq_id_or_eq_idem q <;> simp⟩

/-- On the object of the walking idempotent, `idemHom` is the endomorphism `idem`. -/
lemma idemHom_toKaroubi_obj :
    idemHom ((toKaroubi WalkingIdempotent.{w}).obj .pt) ((toKaroubi _).obj .pt) =
      (toKaroubi _).map idem := (rfl)

/-- The underlying morphism of `idemHom` is `idem`. -/
@[simp]
lemma idemHom_f (x y : Karoubi WalkingIdempotent.{w}) : (idemHom x y).f = idem := by
  obtain ⟨⟨⟩, p, hp⟩ := x
  obtain ⟨⟨⟩, q, hq⟩ := y
  rfl

/-- The morphism `idemHom` absorbs each morphism after it. -/
@[simp]
lemma idemHom_comp {x y z : Karoubi WalkingIdempotent.{w}} (f : y ⟶ z) :
    idemHom x y ≫ f = idemHom x z := by
  obtain ⟨⟨⟩, p, hp⟩ := x
  obtain ⟨⟨⟩, q, hq⟩ := y
  obtain ⟨⟨⟩, r, hr⟩ := z
  obtain ⟨f, hf⟩ := f
  ext
  obtain rfl | rfl := eq_id_or_eq_idem f <;> simp [idemHom]

/-- The morphism `idemHom` absorbs each morphism before it. -/
@[simp]
lemma comp_idemHom {x y z : Karoubi WalkingIdempotent.{w}} (f : x ⟶ y) :
    f ≫ idemHom y z = idemHom x z := by
  obtain ⟨⟨⟩, p, hp⟩ := x
  obtain ⟨⟨⟩, q, hq⟩ := y
  obtain ⟨⟨⟩, r, hr⟩ := z
  obtain ⟨f, hf⟩ := f
  ext
  obtain rfl | rfl := eq_id_or_eq_idem f <;> simp [idemHom]

/-- The two objects of the walking split idempotent are different. -/
lemma splitObj_injective : Function.Injective splitObj.{w} := by
  intro a b h
  have h' : ∀ {x y : Karoubi WalkingIdempotent.{w}}, x = y → (x.p ≍ y.p) := by rintro _ _ rfl; rfl
  have : (if a then 𝟙 pt else idem) = if b then 𝟙 pt else idem :=
    eq_of_heq (h' (x := splitObj a) (y := splitObj b) h)
  cases a <;> cases b <;> simp_all [idem_ne_id.symm]

/-- Two objects `splitObj a` and `splitObj b` are equal exactly when `a = b`. -/
@[simp]
lemma splitObj_inj {a b : Bool} : splitObj.{w} a = splitObj b ↔ a = b :=
  splitObj_injective.eq_iff

/-- Every object of the walking split idempotent is one of the two objects `splitObj b`. -/
lemma exists_splitObj_eq (x : Karoubi WalkingIdempotent.{w}) : ∃ b, splitObj b = x := by
  obtain ⟨⟨⟩, p, hp⟩ := x
  obtain rfl | rfl := eq_id_or_eq_idem p
  · exact ⟨true, by simp [splitObj]⟩
  · exact ⟨false, by simp [splitObj]⟩

/-- Every morphism of the walking split idempotent is `idemHom` or an identity. -/
lemma eq_idemHom_or_eq_eqToHom {x y : Karoubi WalkingIdempotent.{w}} (f : x ⟶ y) :
    f = idemHom x y ∨ ∃ h : x = y, f = eqToHom h := by
  obtain ⟨⟨⟩, p, hp⟩ := x
  obtain ⟨⟨⟩, q, hq⟩ := y
  obtain ⟨f, hf⟩ := f
  obtain rfl | rfl := eq_id_or_eq_idem f
  · right
    have h₀ := idem_ne_id.{w}.symm
    obtain rfl | rfl := eq_id_or_eq_idem p <;> obtain rfl | rfl := eq_id_or_eq_idem q
    · refine ⟨rfl, ?_⟩
      ext
      simp
    all_goals exact absurd (hf.symm.trans (by simp)) h₀
  · left
    ext
    simp [idemHom]

/-- The identity of the image of `idem` is `idemHom`. -/
lemma id_splitObj_false : 𝟙 (splitObj.{w} false) = idemHom _ _ := by
  ext
  simp [splitObj, idemHom]

/-- The identity of the object of the walking idempotent is not `idemHom`. -/
lemma id_splitObj_true_ne : 𝟙 (splitObj.{w} true) ≠ idemHom _ _ := by
  intro h
  have := congrArg Karoubi.Hom.f h
  simp [splitObj, idemHom, idem_ne_id.symm] at this

/-- The only morphism from the image of `idem` to an object is `idemHom`. -/
lemma eq_idemHom_of_left {x y : Karoubi WalkingIdempotent.{w}} (hx : x = splitObj false)
    (f : x ⟶ y) : f = idemHom x y := by
  subst hx
  rw [← Category.id_comp f, id_splitObj_false, idemHom_comp]

/-- The only morphism from an object to the image of `idem` is `idemHom`. -/
lemma eq_idemHom_of_right {x y : Karoubi WalkingIdempotent.{w}} (hy : y = splitObj false)
    (f : x ⟶ y) : f = idemHom x y := by
  subst hy
  rw [← Category.comp_id f, id_splitObj_false, comp_idemHom]

/-- An identity of the object of the walking idempotent is not `idemHom`. -/
lemma eqToHom_ne_idemHom {x y : Karoubi WalkingIdempotent.{w}} (h : x = y)
    (hx : x = splitObj true) : eqToHom h ≠ idemHom x y := by
  subst h hx
  exact id_splitObj_true_ne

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
