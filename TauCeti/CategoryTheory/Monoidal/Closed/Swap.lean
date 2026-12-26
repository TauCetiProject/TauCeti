/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Exchanging the exponent and the source of a map into an internal Hom

In a braided monoidal category `C` with closed objects `A` and `B`, the maps `B ⟶ (A ⟶[C] X)`
and `A ⟶ (B ⟶[C] X)` both correspond to the maps `A ⊗ B ⟶ X`, the second one through the braiding
`B ⊗ A ≅ A ⊗ B`. The resulting bijection `MonoidalClosed.ihomSwapEquiv A B X` exchanges the roles
of the exponent and of the source. It turns precomposition in the source into precomposition with
`pre` in the exponent, and conversely; in a symmetric monoidal category it is an involution
(`MonoidalClosed.ihomSwapEquiv_symm`).

For simplicial sets, a map `B ⟶ Fun(Δ[n], X)` is a family of `n`-simplices of `X` parametrized by
`B`, and the bijection presents it as a single `n`-simplex of the functor complex `Fun(B, X)`.
Horn filling in `Fun(B, X)` thus becomes horn filling for families parametrized by `B`.

Internally, the two iterated internal Homs `[B, [A, X]]` and `[A, [B, X]]` are isomorphic,
naturally in `X` (`MonoidalClosed.ihomCompIhomIso A B`): both functors are right adjoint to
tensoring with `A` and `B`, in the two orders, and the braiding relates these left adjoints.

## Main declarations

* `MonoidalClosed.ihomSwapEquiv A B X : (B ⟶ (A ⟶[C] X)) ≃ (A ⟶ (B ⟶[C] X))`, an involution
  in a symmetric monoidal category (`MonoidalClosed.ihomSwapEquiv_symm`).
* `MonoidalClosed.ihomSwapEquiv_comp_pre_app`, `MonoidalClosed.ihomSwapEquiv_comp`: its
  naturality in the exponent and in the source.
* `MonoidalClosed.ihomCompIhomIso A B : ihom A ⋙ ihom B ≅ ihom B ⋙ ihom A`, the internal form
  of the exchange, with components `MonoidalClosed.ihomCompIhomIso_hom_app`.
-/

public section

namespace CategoryTheory.MonoidalClosed

open MonoidalCategory

universe v u

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- In a braided monoidal category, the maps `B ⟶ (A ⟶[C] X)` correspond to the maps
`A ⟶ (B ⟶[C] X)`, for closed objects `A` and `B`: both are curried forms of maps `A ⊗ B ⟶ X`, up
to the braiding. -/
noncomputable def ihomSwapEquiv (A B X : C) [Closed A] [Closed B] :
    (B ⟶ (ihom A).obj X) ≃ (A ⟶ (ihom B).obj X) :=
  ((ihom.adjunction A).homEquiv B X).symm.trans <|
    ((β_ B A).symm.homCongr (Iso.refl X)).trans ((ihom.adjunction B).homEquiv A X)

variable {A A' B B' X : C}

/-- The exchange of exponent and source curries the braided uncurried map. -/
lemma ihomSwapEquiv_apply [Closed A] [Closed B] (g : B ⟶ (ihom A).obj X) :
    ihomSwapEquiv A B X g = curry ((β_ B A).hom ≫ uncurry g) := by
  simp [ihomSwapEquiv, curry, uncurry]

/-- The inverse exchange curries the uncurried map composed with the inverse braiding. -/
lemma ihomSwapEquiv_symm_apply [Closed A] [Closed B] (g : A ⟶ (ihom B).obj X) :
    (ihomSwapEquiv A B X).symm g = curry ((β_ B A).inv ≫ uncurry g) := by
  simp [ihomSwapEquiv, curry, uncurry]

/-- Exchanging exponent and source turns precomposition with `pre f` into precomposition with
`f`. -/
lemma ihomSwapEquiv_comp_pre_app [Closed A] [Closed A'] [Closed B] (f : A' ⟶ A)
    (g : B ⟶ (ihom A).obj X) :
    ihomSwapEquiv A' B X (g ≫ (pre f).app X) = f ≫ ihomSwapEquiv A B X g := by
  rw [ihomSwapEquiv_apply, ihomSwapEquiv_apply, uncurry_pre_app,
    ← BraidedCategory.braiding_naturality_right_assoc, curry_natural_left]

/-- Exchanging exponent and source turns precomposition with `i` into precomposition with
`pre i`. -/
lemma ihomSwapEquiv_comp [Closed A] [Closed B] [Closed B'] (i : B' ⟶ B)
    (g : B ⟶ (ihom A).obj X) :
    ihomSwapEquiv A B' X (i ≫ g) = ihomSwapEquiv A B X g ≫ (pre i).app X := by
  rw [ihomSwapEquiv_apply, ihomSwapEquiv_apply, uncurry_natural_left,
    ← BraidedCategory.braiding_naturality_left_assoc, curry_pre_app]

/-- In a braided monoidal category, internal Homs out of closed objects `A` and `B` commute:
`[B, [A, X]] ≅ [A, [B, X]]`, naturally in `X`. Both composites are right adjoints, of tensoring
with `B` then `A` and of tensoring with `A` then `B`, and this isomorphism is conjugate to the
isomorphism `B ⊗ (A ⊗ Y) ≅ A ⊗ (B ⊗ Y)` given by the associators and the braiding `β_ B A`. -/
noncomputable def ihomCompIhomIso (A B : C) [Closed A] [Closed B] :
    ihom A ⋙ ihom B ≅ ihom B ⋙ ihom A :=
  conjugateIsoEquiv ((ihom.adjunction B).comp (ihom.adjunction A))
    ((ihom.adjunction A).comp (ihom.adjunction B))
    ((tensorLeftTensor B A).symm ≪≫ (tensoringLeft C).mapIso (β_ B A) ≪≫ tensorLeftTensor A B)

/-- The exchange `[B, [A, X]] ⟶ [A, [B, X]]` is the double currying of the map
`B ⊗ (A ⊗ [B, [A, X]]) ⟶ X` that braids `B` past `A` and then evaluates at `B` and at `A`. -/
lemma ihomCompIhomIso_hom_app (A B X : C) [Closed A] [Closed B] :
    (ihomCompIhomIso A B).hom.app X = curry (curry ((α_ B A _).inv ≫ (β_ B A).hom ▷ _ ≫
      (α_ A B _).hom ≫ A ◁ (ihom.ev B).app _ ≫ (ihom.ev A).app X)) := by
  rw [eq_curry_iff, eq_curry_iff, uncurry_eq, uncurry_eq, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  -- Both sides are the transposes along the counits in the defining property of the conjugate.
  refine Eq.trans ?_ ((conjugateEquiv_counit ((ihom.adjunction B).comp (ihom.adjunction A))
    ((ihom.adjunction A).comp (ihom.adjunction B))
    ((tensorLeftTensor B A).symm ≪≫ (tensoringLeft C).mapIso (β_ B A) ≪≫
      tensorLeftTensor A B).hom X).trans ?_)
  · simp only [ihomCompIhomIso, conjugateIsoEquiv_apply_hom, Adjunction.comp_counit_app,
      Functor.comp_map, curriedTensor_obj_map, ihom.ihom_adjunction_counit]
  · simp

/-- Uncurrying both variables of an exchanged family amounts to braiding the two
parameters, leaving the indexing object untouched. -/
lemma uncurry_uncurry_comp_ihomCompIhomIso_hom_app {P : C} [Closed A] [Closed B]
    (h : P ⟶ (ihom B).obj ((ihom A).obj X)) :
    uncurry (uncurry (h ≫ (ihomCompIhomIso A B).hom.app X)) =
      (α_ B A P).inv ≫ (β_ B A).hom ▷ P ≫ (α_ A B P).hom ≫ uncurry (uncurry h) := by
  rw [uncurry_natural_left, uncurry_natural_left, ihomCompIhomIso_hom_app,
    uncurry_curry, uncurry_curry, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← uncurry_eq, ← uncurry_eq]

/-- Naturality of the exchange in its first exponent. -/
@[reassoc]
lemma ihom_map_pre_app_comp_ihomCompIhomIso_hom_app [Closed A] [Closed A']
    (i : A' ⟶ A) (B X : C) [Closed B] :
    (ihom B).map ((pre i).app X) ≫ (ihomCompIhomIso A' B).hom.app X =
      (ihomCompIhomIso A B).hom.app X ≫ (pre i).app ((ihom B).obj X) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_comp_ihomCompIhomIso_hom_app, uncurry_ihom_map,
    uncurry_pre_app, uncurry_pre_app, uncurry_natural_left, ihomCompIhomIso_hom_app,
    uncurry_curry, uncurry_curry, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_right,
    comp_whiskerRight_assoc, associator_naturality_left_assoc,
    uncurry_eq]

/-- Naturality of the exchange in its second exponent. -/
@[reassoc]
lemma pre_app_comp_ihomCompIhomIso_hom_app [Closed B] [Closed B']
    (i : B' ⟶ B) (A X : C) [Closed A] :
    (pre i).app ((ihom A).obj X) ≫ (ihomCompIhomIso A B').hom.app X =
      (ihomCompIhomIso A B).hom.app X ≫ (ihom A).map ((pre i).app X) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_comp_ihomCompIhomIso_hom_app, uncurry_pre,
    uncurry_natural_left, uncurry_natural_right, uncurry_pre_app, ihomCompIhomIso_hom_app,
    uncurry_curry, uncurry_curry, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_left,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc, uncurry_eq]

end Braided

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- In a symmetric monoidal category, exchanging exponent and source is an involution. -/
@[simp]
lemma ihomSwapEquiv_symm (A B X : C) [Closed A] [Closed B] :
    (ihomSwapEquiv A B X).symm = ihomSwapEquiv B A X := by
  ext g
  rw [ihomSwapEquiv_symm_apply, ihomSwapEquiv_apply,
    ← SymmetricCategory.braiding_swap_eq_inv_braiding]

/-- A lift after swapping the source and exponent gives a lift before swapping. -/
lemma comp_ihomSwapEquiv_eq_of_comp_pre {A A' B X : C} [Closed A] [Closed A'] [Closed B]
    (f : A' ⟶ A) {l : B ⟶ (ihom A).obj X} {g : A' ⟶ (ihom B).obj X}
    (hl : l ≫ (pre f).app X = ihomSwapEquiv _ _ _ g) :
    f ≫ ihomSwapEquiv _ _ _ l = g := by
  rw [← ihomSwapEquiv_comp_pre_app, hl, ← ihomSwapEquiv_symm, Equiv.symm_apply_apply]

end Symmetric

end CategoryTheory.MonoidalClosed
