/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.Subterminal

/-!
# Thin categories: induced categories, naturality and functors

A category is thin (`Quiver.IsThin`) when there is at most one morphism between any two objects.
Mathlib records that functor categories into a thin category are thin, that the opposite of a thin
category is thin, and that every functor out of a thin category is faithful. This file records one
further closure property: a category induced along a map into a thin category is thin. It also
records that every object of a thin category is subterminal, and a naturality computation for a
natural transformation `η : F ⟶ G ⋙ H` where `G` lands in a thin category, in which thinness makes
the two morphisms of that category that arise equal.

Finally, a functor out of a thin category sends any two composites with the same source and target
to the same morphism, and every endomorphism to the identity; into a concrete category, the same
holds on elements. For a presheaf on the opens of a topological space, these say that restriction
maps compose to the restriction between the endpoints, and that restriction from an open to itself
is the identity.

The motivating instance of the closure property is the category of members of a family `B` of
opens of a topological space, `InducedCategory (Opens X) (Subtype.val : B → Opens X)`, which indexes
the limits describing a presheaf adapted to `B`. Thinness makes the functor laws of functors between
such index categories instances of `Subsingleton.elim`, and it makes their faithfulness automatic.
It does not by itself make such a functor full: a preimage must still be constructed, although
thinness then discharges the equation the preimage has to satisfy.

## Main results

* `TauCeti.CategoryTheory.instIsThinInducedCategory`: a category induced along a map into a thin
  category is thin.
* `CategoryTheory.isSubterminal_of_isThin`: every object of a thin category is subterminal.
* `CategoryTheory.NatTrans.map_comp_app_comp_map_comp_map`: moving `η : F ⟶ G ⋙ H` past a map
  `F.map a`, when `G` lands in a thin category.
* `CategoryTheory.Functor.map_comp_map_eq_map_comp_map`: a functor out of a thin category sends
  every square to a commutative square.
* `CategoryTheory.Functor.map_comp_map_eq`: a functor out of a thin category sends a composite of
  two morphisms to the image of any morphism between the endpoints.
* `CategoryTheory.Functor.inv_eq_map_of_hom_eq_map`: for a functor `F` out of a thin category, if
  an isomorphism `F.obj X ≅ F.obj Y` is the image of a morphism `X ⟶ Y`, then its inverse is the
  image of any morphism `Y ⟶ X`.
* `CategoryTheory.Functor.map_eq_id`: a functor out of a thin category sends every endomorphism to
  the identity.
* `CategoryTheory.Functor.map_apply_eq_self`, `CategoryTheory.Functor.map_map_apply`: the same
  statements on elements, for a functor into a concrete category.
-/

public section

namespace TauCeti

namespace CategoryTheory

open _root_.CategoryTheory

/-- A category induced along a map into a thin category is thin. -/
instance instIsThinInducedCategory {C D : Type*} [Category* D] [Quiver.IsThin D] (F : C → D) :
    Quiver.IsThin (InducedCategory D F) :=
  fun _ _ ↦ InducedCategory.homEquiv.subsingleton

end CategoryTheory

end TauCeti

/-- Every object of a thin category is subterminal. -/
theorem CategoryTheory.isSubterminal_of_isThin {C : Type*} [Category* C] [Quiver.IsThin C]
    (X : C) : IsSubterminal X :=
  fun _ _ _ ↦ Subsingleton.elim _ _

namespace CategoryTheory.NatTrans

/-- **Moving a natural transformation past a map, when the target is thin.** For functors
`F : 𝒟 ⥤ 𝒞`, `G : 𝒟 ⥤ ℰ` and `H : ℰ ⥤ 𝒞` with `ℰ` thin, and `η : F ⟶ G ⋙ H`, the map `F.map a`
followed by `η.app B'` and the image under `H` of a morphism out of `G.obj B'` is `η.app W` followed
by the image of the unique morphism. The equalities `h₁ : B = B'` and `h₂ : Z₁ = Z₁'` allow the
objects to be identified along the way; applied with `rfl`, they absorb casts `eqToHom` between
objects that are only definitionally equal. -/
theorem map_comp_app_comp_map_comp_map {𝒞 𝒟 ℰ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ]
    [Quiver.IsThin ℰ] {F : 𝒟 ⥤ 𝒞} {G : 𝒟 ⥤ ℰ} {H : ℰ ⥤ 𝒞} (η : F ⟶ G ⋙ H) {W B B' : 𝒟}
    {Z₁ Z₁' Z₂ : ℰ} (a : W ⟶ B) (h₁ : B = B') (k₁ : G.obj B' ⟶ Z₁) (h₂ : Z₁ = Z₁')
    (k₂ : Z₁' ⟶ Z₂) (l : G.obj W ⟶ Z₂) :
    (F.map a ≫ eqToHom (congrArg F.obj h₁) ≫ η.app B' ≫ H.map k₁ ≫
      eqToHom (congrArg H.obj h₂)) ≫ H.map k₂ = η.app W ≫ H.map l := by
  subst h₁ h₂
  simp [Subsingleton.elim l (G.map a ≫ k₁ ≫ k₂)]

end CategoryTheory.NatTrans

namespace CategoryTheory.Functor

/-- A functor out of a thin category sends every square to a commutative square: the two
composites `f ≫ v` and `u ≫ g` from `a` to `b` are equal, hence so are their images. -/
theorem map_comp_map_eq_map_comp_map {J C : Type*} [Category* J] [Quiver.IsThin J] [Category* C]
    (G : J ⥤ C) {a c c' b : J} (f : a ⟶ c) (v : c ⟶ b) (u : a ⟶ c') (g : c' ⟶ b) :
    G.map f ≫ G.map v = G.map u ≫ G.map g := by
  rw [← G.map_comp, ← G.map_comp, Subsingleton.elim (f ≫ v) (u ≫ g)]

section

variable {J C : Type*} [Category* J] [Quiver.IsThin J] [Category* C]

/-- A functor out of a thin category sends the composite of two morphisms to the image of any
morphism between the endpoints: in a thin category there is only one such morphism. -/
@[reassoc]
theorem map_comp_map_eq (F : J ⥤ C) {X Y Z : J} (i : X ⟶ Y) (j : Y ⟶ Z) (k : X ⟶ Z) :
    F.map i ≫ F.map j = F.map k := by
  rw [← F.map_comp, Subsingleton.elim (i ≫ j) k]

/-- Let `F` be a functor out of a thin category. If the morphism of an isomorphism
`F.obj X ≅ F.obj Y` is the image of a morphism `X ⟶ Y`, then its inverse is the image of any
morphism `Y ⟶ X`. -/
theorem inv_eq_map_of_hom_eq_map (F : J ⥤ C) {X Y : J} (e : F.obj X ≅ F.obj Y) {i : X ⟶ Y}
    (h : e.hom = F.map i) (j : Y ⟶ X) : e.inv = F.map j :=
  Iso.inv_ext (by rw [h, map_comp_map_eq F i j (𝟙 X), F.map_id])

/-- A functor out of a thin category sends every endomorphism to the identity: in a thin category
the only endomorphism of an object is the identity. -/
@[simp]
theorem map_eq_id (F : J ⥤ C) {X : J} (i : X ⟶ X) : F.map i = 𝟙 (F.obj X) := by
  rw [Subsingleton.elim i (𝟙 _), F.map_id]

/-- For a functor `F` out of a thin category, following a morphism `a` into `F.obj X` by the images
of morphisms `X ⟶ Y` and `Y ⟶ X` gives back `a`. The left side is bracketed as
`(a ≫ F.map i) ≫ F.map j`, so that the lemma applies by `exact` even when `Y` is only
definitionally equal to the object occurring in the goal. -/
theorem comp_map_comp_map_eq_self {F : J ⥤ C} {A : C} {X Y : J} (a : A ⟶ F.obj X) (i : X ⟶ Y)
    (j : Y ⟶ X) : (a ≫ F.map i) ≫ F.map j = a := by
  rw [Category.assoc, map_comp_map_eq F i j (𝟙 X), F.map_id, Category.comp_id]

variable {FC : C → C → Type*} {CC : C → Type*} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory C FC]

/-- A functor out of a thin category into a concrete category sends every endomorphism to the
identity on elements. -/
theorem map_apply_eq_self (F : J ⥤ C) {X : J} (i : X ⟶ X) (s : ToType (F.obj X)) :
    F.map i s = s := by
  rw [map_eq_id, ConcreteCategory.id_apply]

/-- For a functor out of a thin category into a concrete category, the images of two successive
morphisms, applied to an element, agree with the image of any morphism between the endpoints. -/
theorem map_map_apply (F : J ⥤ C) {X Y Z : J} (i : X ⟶ Y) (j : Y ⟶ Z) (k : X ⟶ Z)
    (s : ToType (F.obj X)) : F.map j (F.map i s) = F.map k s := by
  rw [← ConcreteCategory.comp_apply, map_comp_map_eq F i j k]

/-- For a functor out of a thin category into a concrete category, the images of any two
composites of two morphisms with the same endpoints agree on elements, whatever the intermediate
objects. -/
theorem map_map_apply_eq_map_map_apply (F : J ⥤ C) {X Y₁ Y₂ Z : J} (a : X ⟶ Y₁) (b : Y₁ ⟶ Z)
    (c : X ⟶ Y₂) (d : Y₂ ⟶ Z) (s : ToType (F.obj X)) :
    F.map b (F.map a s) = F.map d (F.map c s) := by
  rw [map_map_apply F a b (a ≫ b), map_map_apply F c d (a ≫ b)]

end

end CategoryTheory.Functor

end
