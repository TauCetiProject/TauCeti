/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Internal currying-uncurrying lemmas for closed monoidal categories

This file supplements `Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying` with:

* `CategoryTheory.MonoidalClosed.ihomCurryNatIso`: internal currying natural in all variables;
* `CategoryTheory.MonoidalClosed.unitNatIso_inv_app`: component formula for `unitNatIso.inv`;
* `CategoryTheory.MonoidalClosed.ihomCurryIso_hom_comp_unitNatIso_inv`: comparing
  `ihomCurryIso A (𝟙_ C) Z` with `unitNatIso.inv` recovers precomposition by `(ρ_ A).inv`;
* `CategoryTheory.MonoidalClosed.uncurry_uncurry_comp_ihomCurryIso_hom`: double uncurrying
  after `ihomCurryIso A B Z` undoes the associator and uncurries.
-/

public section

namespace CategoryTheory.MonoidalClosed

open Category MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- On components, `MonoidalClosed.unitNatIso.inv.app X` unitor-shifts and evaluates at `𝟙_ C`. -/
@[reassoc]
lemma unitNatIso_inv_app [Closed (𝟙_ C)] (X : C) :
    unitNatIso.inv.app X = (λ_ ((ihom (𝟙_ C)).obj X)).inv ≫ (ihom.ev (𝟙_ C)).app X := by
  simp [unitNatIso]

/-- Daniel Carranza's internal currying isomorphism as a natural isomorphism in the target. -/
noncomputable def ihomCurryNatIso (A B : C) [Closed A] [Closed B] [Closed (A ⊗ B)] :
    ihom (A ⊗ B) ≅ ihom A ⋙ ihom B :=
  NatIso.ofComponents (fun Z ↦ ihomCurryIso A B Z) (by
    intro X Y f
    apply uncurry_injective
    apply uncurry_injective
    rw [Functor.comp_map, uncurry_natural_right, uncurry_natural_right,
      uncurry_natural_left, uncurry_natural_left, ihomCurryIso_hom, ihomCurryIso_hom,
      uncurry_uncurry_ihomCurry, uncurry_uncurry_ihomCurry, associator_inv_naturality_right_assoc,
      ← uncurry_eq, uncurry_ihom_map, Category.assoc])

/-- On each object, natural currying is the internal currying isomorphism. -/
@[simp]
lemma ihomCurryNatIso_hom_app (A B X : C) [Closed A] [Closed B] [Closed (A ⊗ B)] :
    (ihomCurryNatIso A B).hom.app X = (ihomCurryIso A B X).hom := by rfl

/-- Comparing `ihomCurryIso A (𝟙_ C) Z` with `MonoidalClosed.unitNatIso.inv` recovers precomposition
with the inverse right unitor `(ρ_ A).inv`. -/
@[reassoc]
theorem ihomCurryIso_hom_comp_unitNatIso_inv (A Z : C)
    [Closed A] [Closed (𝟙_ C)] [Closed (A ⊗ 𝟙_ C)] :
    (ihomCurryIso A (𝟙_ C) Z).hom ≫ unitNatIso.inv.app ((ihom A).obj Z) =
      (pre (ρ_ A).inv).app Z := by
  apply uncurry_injective
  rw [uncurry_pre, uncurry_eq, unitNatIso_inv_app,
    ← Category.assoc (ihomCurryIso A (𝟙_ C) Z).hom,
    leftUnitor_inv_naturality, Category.assoc, whiskerLeft_comp, Category.assoc,
    ← uncurry_eq, ← uncurry_eq,
    ihomCurryIso_hom, uncurry_uncurry_ihomCurry]
  simp only [Functor.id_obj]
  rw [← Category.assoc]
  congr 1
  monoidal

/-- Double uncurrying after `ihomCurryIso A B Z` undoes the associator and uncurries. -/
theorem uncurry_uncurry_comp_ihomCurryIso_hom {A B X Z : C}
    [Closed A] [Closed B] [Closed (A ⊗ B)] (f : X ⟶ (ihom (A ⊗ B)).obj Z) :
    uncurry (uncurry (f ≫ (ihomCurryIso A B Z).hom)) = (α_ A B X).inv ≫ uncurry f := by
  rw [uncurry_natural_left, uncurry_natural_left,
    ihomCurryIso_hom, uncurry_uncurry_ihomCurry,
    associator_inv_naturality_right_assoc, ← uncurry_eq]

/-- Internal currying intertwines simultaneous precomposition in both tensor factors with
successive precomposition in the nested internal homs. -/
@[reassoc]
lemma pre_tensorHom_app_comp_ihomCurryIso_hom {A B A' B' : C}
    [Closed A] [Closed B] [Closed (A ⊗ B)] [Closed A'] [Closed B'] [Closed (A' ⊗ B')]
    (f : A ⟶ A') (g : B ⟶ B') (Z : C) :
    (pre (f ⊗ₘ g)).app Z ≫ (ihomCurryIso A B Z).hom =
      (ihomCurryIso A' B' Z).hom ≫ (ihom B').map ((pre f).app Z) ≫
        (pre g).app ((ihom A).obj Z) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_comp_ihomCurryIso_hom, uncurry_pre, ← Category.assoc (ihomCurryIso _ _ _).hom,
    uncurry_pre_app,
    uncurry_natural_right, uncurry_natural_left, uncurry_pre_app,
    ihomCurryIso_hom, uncurry_uncurry_ihomCurry, associator_inv_naturality_left_assoc,
    associator_inv_naturality_middle_assoc, tensorHom_def', comp_whiskerRight, Category.assoc]

end CategoryTheory.MonoidalClosed
