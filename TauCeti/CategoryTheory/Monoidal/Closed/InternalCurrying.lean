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

* `TauCeti.MonoidalClosed.ihomCurryNatIso`, internal currying natural in the target,
* `TauCeti.MonoidalClosed.pre_tensorHom_app_comp_ihomCurryIso_hom`, simultaneous precomposition
  in both tensor factors, and
  `TauCeti.MonoidalClosed.pre_app_comp_ihomCurryIso_hom_of_comm`, the resulting square
  of nested internal homs associated to a commutative tensor square,
* `CategoryTheory.MonoidalClosed.unitNatIso_inv_app`: component formula for `unitNatIso.inv`;
* `CategoryTheory.MonoidalClosed.ihomCurryIso_hom_comp_unitNatIso_inv`: comparing
  `ihomCurryIso A (𝟙_ C) Z` with `unitNatIso.inv` recovers precomposition by `(ρ_ A).inv`;
* `CategoryTheory.MonoidalClosed.uncurry_uncurry_comp_ihomCurryIso_hom`: double uncurrying
  after `ihomCurryIso A B Z` undoes the associator and uncurries.
* `CategoryTheory.MonoidalClosed.pre_whiskerLeft_app_comp_ihomCurryIso_hom`: naturality of
  `ihomCurryIso A B Z` in `B`.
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

/-- The internal currying isomorphism `C(A ⊗ B, Z) ≅ C(B, C(A, Z))` is natural in `B`:
precomposition with `A ◁ f` corresponds to precomposition with `f`. -/
@[reassoc]
theorem pre_whiskerLeft_app_comp_ihomCurryIso_hom {A B B' : C} (Z : C) [Closed A] [Closed B]
    [Closed B'] [Closed (A ⊗ B)] [Closed (A ⊗ B')] (f : B ⟶ B') :
    (pre (A ◁ f)).app Z ≫ (ihomCurryIso A B Z).hom =
      (ihomCurryIso A B' Z).hom ≫ (pre f).app ((ihom A).obj Z) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_comp_ihomCurryIso_hom, uncurry_pre, uncurry_pre_app, uncurry_natural_left,
    ihomCurryIso_hom, uncurry_uncurry_ihomCurry, associator_inv_naturality_middle_assoc]

end CategoryTheory.MonoidalClosed

open CategoryTheory MonoidalCategory CategoryTheory.MonoidalClosed

namespace TauCeti.MonoidalClosed

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The right adjoint mate of the inverse associator gives internal currying naturally
in the target. -/
noncomputable def ihomCurryNatIso (A B : C) [Closed A] [Closed B] [Closed (A ⊗ B)] :
    ihom (A ⊗ B) ≅ ihom A ⋙ ihom B :=
  conjugateIsoEquiv (ihom.adjunction (A ⊗ B)) ((ihom.adjunction B).comp (ihom.adjunction A))
    (tensorLeftTensor A B).symm

/-- On each object the mate is Daniel Carranza's internal currying isomorphism. -/
@[simp]
lemma ihomCurryNatIso_hom_app (A B X : C) [Closed A] [Closed B] [Closed (A ⊗ B)] :
    (ihomCurryNatIso A B).hom.app X = (ihomCurryIso A B X).hom := by
  apply uncurry_injective
  apply uncurry_injective
  have h := conjugateEquiv_counit (ihom.adjunction (A ⊗ B))
    ((ihom.adjunction B).comp (ihom.adjunction A)) (tensorLeftTensor A B).inv X
  rw [ihomCurryNatIso, conjugateIsoEquiv_apply_hom]
  simp only [Functor.comp_map, Adjunction.comp_counit_app, tensorLeftTensor_inv_app,
    ihom.ihom_adjunction_counit] at h
  rw [ihomCurryIso_hom, uncurry_uncurry_ihomCurry]
  simp only [uncurry_eq, whiskerLeft_comp, Category.assoc]
  exact h

/-- The inverse component is internal uncurrying. -/
@[simp]
lemma ihomCurryNatIso_inv_app (A B X : C) [Closed A] [Closed B] [Closed (A ⊗ B)] :
    (ihomCurryNatIso A B).inv.app X = (ihomCurryIso A B X).inv := by
  apply (cancel_mono (ihomCurryIso A B X).hom).1
  rw [Iso.inv_hom_id, ← ihomCurryNatIso_hom_app, Iso.inv_hom_id_app]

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
  rw [uncurry_uncurry_comp_ihomCurryIso_hom, uncurry_pre,
    ← Category.assoc (ihomCurryIso _ _ _).hom]
  simp only [uncurry_pre_app, uncurry_natural_right]
  rw [uncurry_natural_left, uncurry_pre_app]
  have h := uncurry_uncurry_comp_ihomCurryIso_hom (A := A') (B := B') (Z := Z)
    (𝟙 ((ihom (A' ⊗ B')).obj Z))
  rw [Category.id_comp, uncurry_id_eq_ev] at h
  simp only [h, tensorHom_def', comp_whiskerRight,
    Category.assoc]
  rw [associator_inv_naturality_left_assoc, associator_inv_naturality_middle_assoc]

end TauCeti.MonoidalClosed

namespace CategoryTheory.MonoidalClosed

open MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Transport a square over a tensor product to a square of internal homs. -/
lemma _root_.TauCeti.MonoidalClosed.pre_app_comp_ihomCurryIso_hom_of_comm
    {A B A' B' M N : C} [Closed A] [Closed B] [Closed A'] [Closed B']
    [Closed (A ⊗ B)] [Closed (A' ⊗ B')] [Closed M] [Closed N]
    (a : A ⊗ B ⟶ M) (b : A' ⊗ B' ⟶ N) (f : A ⟶ A') (g : B ⟶ B') (h : M ⟶ N)
    (w : a ≫ h = (f ⊗ₘ g) ≫ b) (E : C) :
    (MonoidalClosed.pre h).app E ≫ (MonoidalClosed.pre a).app E ≫ (ihomCurryIso A B E).hom =
      ((MonoidalClosed.pre b).app E ≫ (ihomCurryIso A' B' E).hom) ≫
        (CategoryTheory.ihom B').map ((MonoidalClosed.pre f).app E) ≫
          (MonoidalClosed.pre g).app ((CategoryTheory.ihom A).obj E) := by
  have hw := NatTrans.congr_app (congrArg (fun k ↦ MonoidalClosed.pre k) w) E
  simp only [pre_map, NatTrans.comp_app] at hw
  rw [← Category.assoc, hw, Category.assoc,
    TauCeti.MonoidalClosed.pre_tensorHom_app_comp_ihomCurryIso_hom,
    Category.assoc _ (ihomCurryIso _ _ _).hom]

end CategoryTheory.MonoidalClosed
