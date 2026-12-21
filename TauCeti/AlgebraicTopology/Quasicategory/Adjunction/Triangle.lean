/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.TwoMorphism
import TauCeti.CategoryTheory.Bicategory.Adjunction.Strict
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Triangle identities for adjunctions of quasicategories

Homotopies representing the unit and counit satisfy the two triangle identities in
the homotopy category of the corresponding functor quasicategories.
-/

public section

universe u

open CategoryTheory SSet SSet.QCat SSet.Homotopy

namespace CategoryTheory.Bicategory.Adjunction

open Bicategory in
private lemma associator_hom_eq_id {A B C D : QCat.{u}}
    (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) :
    (α_ f g h).hom = 𝟙 (f ≫ g ≫ h) := by
  -- Associativity of the underlying simplicial maps is definitional.
  erw [Strict.associator_eqToIso, eqToIso.hom]
  rfl

open Bicategory in
private lemma associator_inv_eq_id {A B C D : QCat.{u}}
    (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) :
    (α_ f g h).inv = 𝟙 (f ≫ g ≫ h) := by
  -- Associativity of the underlying simplicial maps is definitional.
  erw [Strict.associator_eqToIso, eqToIso.inv]
  rfl

open Bicategory in
/-- The right adjunction triangle for homotopies representing the unit and counit. -/
lemma right_triangle_homotopyClass₂ {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Bicategory.Adjunction F G)
    (H : Homotopy (𝟙 C.obj) (F.hom ≫ G.hom)) (J : Homotopy (G.hom ≫ F.hom) (𝟙 D.obj))
    (hH : homotopyClass₂ (f := 𝟙 C) (g := F ≫ G) H = adj.unit)
    (hJ : homotopyClass₂ (f := G ≫ F) (g := 𝟙 D) J = adj.counit) :
    homotopyClass₂ (f := G) (g := G ≫ F ≫ G) (H.precomp G.hom) ≫
      homotopyClass₂ (f := G ≫ F ≫ G) (g := G) (J.postcomp G.hom) = 𝟙 G := by
  have h₁ := homotopyClass₂_precomp (f := 𝟙 C) (g := F ≫ G) H G
  have h₂ := homotopyClass₂_postcomp (f := G ≫ F) (g := 𝟙 D) J G
  rw [hH] at h₁
  rw [hJ] at h₂
  have ht := adj.rightZigzag_eq_eqToHom
  -- The bicategory and underlying category instances agree after unfolding.
  erw [rightZigzag_eq] at ht
  -- The strict associator and the equality on the unit composite are definitional for QCat.
  have hi : (α_ G F G).inv = 𝟙 (G ≫ F ≫ G) := associator_inv_eq_id _ _ _
  have hti : G ◁ adj.unit ≫ adj.counit ▷ G = 𝟙 G := by
    erw [hi] at ht
    exact (congrArg (G ◁ adj.unit ≫ ·) (Category.id_comp (adj.counit ▷ G))).symm.trans ht
  exact (congrArg₂ (· ≫ ·) h₁ h₂).trans hti

open Bicategory in
/-- The left adjunction triangle for homotopies representing the unit and counit. -/
lemma left_triangle_homotopyClass₂ {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Bicategory.Adjunction F G)
    (H : Homotopy (𝟙 C.obj) (F.hom ≫ G.hom)) (J : Homotopy (G.hom ≫ F.hom) (𝟙 D.obj))
    (hH : homotopyClass₂ (f := 𝟙 C) (g := F ≫ G) H = adj.unit)
    (hJ : homotopyClass₂ (f := G ≫ F) (g := 𝟙 D) J = adj.counit) :
    homotopyClass₂ (f := F) (g := F ≫ G ≫ F) (H.postcomp F.hom) ≫
      homotopyClass₂ (f := F ≫ G ≫ F) (g := F) (J.precomp F.hom) = 𝟙 F := by
  have h₁ := homotopyClass₂_postcomp (f := 𝟙 C) (g := F ≫ G) H F
  have h₂ := homotopyClass₂_precomp (f := G ≫ F) (g := 𝟙 D) J F
  rw [hH] at h₁
  rw [hJ] at h₂
  have ht := adj.leftZigzag_eq_eqToHom
  -- The bicategory and underlying category instances agree after unfolding.
  erw [leftZigzag_eq] at ht
  -- The strict associator and the equality on the unit composite are definitional for QCat.
  have hi : (α_ F G F).hom = 𝟙 (F ≫ G ≫ F) := associator_hom_eq_id _ _ _
  have hti : adj.unit ▷ F ≫ F ◁ adj.counit = 𝟙 F := by
    erw [hi] at ht
    exact (congrArg (adj.unit ▷ F ≫ ·) (Category.id_comp (F ◁ adj.counit))).symm.trans ht
  exact (congrArg₂ (· ≫ ·) h₁ h₂).trans hti

end CategoryTheory.Bicategory.Adjunction
