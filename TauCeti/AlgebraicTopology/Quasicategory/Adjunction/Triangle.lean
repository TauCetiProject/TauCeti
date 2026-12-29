/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.TwoMorphism
import TauCeti.CategoryTheory.Bicategory.Adjunction.Strict
import TauCeti.CategoryTheory.Bicategory.Strict.Basic

/-!
# Triangle identities for adjunctions of quasicategories

Homotopies representing the unit and counit satisfy the two triangle identities in
the homotopy category of the corresponding functor quasicategories. Conversely, two homotopies that
satisfy these identities are the unit and the counit of an adjunction
(`CategoryTheory.Bicategory.Adjunction.ofHomotopies`).
-/

public section

universe u

open CategoryTheory SSet SSet.QCat SSet.Homotopy

namespace CategoryTheory.Bicategory.Adjunction

open Bicategory in
/-- The right adjunction triangle for homotopies representing the unit and counit. -/
lemma right_triangle_homotopyClass₂ {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Bicategory.Adjunction F G)
    (H : Homotopy (𝟙 C.obj) (F.hom ≫ G.hom)) (J : Homotopy (G.hom ≫ F.hom) (𝟙 D.obj))
    (hH : homotopyClass₂ (f := 𝟙 C) (g := F ≫ G) H = adj.unit)
    (hJ : homotopyClass₂ (f := G ≫ F) (g := 𝟙 D) J = adj.counit) :
    homotopyClass₂ (f := G) (g := G ≫ F ≫ G) (H.precomp G.hom) ≫
      homotopyClass₂ (f := G ≫ F ≫ G) (g := G) (J.postcomp G.hom) = 𝟙 G := by
  -- The endpoints of the whiskered homotopies are those of the triangle: composition of simplicial
  -- maps is definitionally unital and associative.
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
  -- The endpoints of the whiskered homotopies are those of the triangle: composition of simplicial
  -- maps is definitionally unital and associative.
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

open Bicategory in
/-- An adjunction of quasicategories from homotopies that represent the unit and the counit and
satisfy the two triangle identities in the homotopy categories of the functor quasicategories. -/
noncomputable def ofHomotopies {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (H : Homotopy (𝟙 C.obj) (F.hom ≫ G.hom)) (J : Homotopy (G.hom ≫ F.hom) (𝟙 D.obj))
    (hl : homotopyClass₂ (f := F) (g := F ≫ G ≫ F) (H.postcomp F.hom) ≫
      homotopyClass₂ (f := F ≫ G ≫ F) (g := F) (J.precomp F.hom) = 𝟙 F)
    (hr : homotopyClass₂ (f := G) (g := G ≫ F ≫ G) (H.precomp G.hom) ≫
      homotopyClass₂ (f := G ≫ F ≫ G) (g := G) (J.postcomp G.hom) = 𝟙 G) :
    Bicategory.Adjunction F G where
  unit := homotopyClass₂ (f := 𝟙 C) (g := F ≫ G) H
  counit := homotopyClass₂ (f := G ≫ F) (g := 𝟙 D) J
  left_triangle := by
    have h₁ := homotopyClass₂_postcomp (f := 𝟙 C) (g := F ≫ G) H F
    have h₂ := homotopyClass₂_precomp (f := G ≫ F) (g := 𝟙 D) J F
    -- The strict unitors are definitional for QCat.
    refine Eq.trans ?_ (Strict.leftUnitor_hom_comp_rightUnitor_inv F).symm
    -- The bicategory and underlying category instances agree after unfolding.
    erw [leftZigzag_eq, associator_hom_eq_id, ← h₁, ← h₂]
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans hl
  right_triangle := by
    have h₁ := homotopyClass₂_precomp (f := 𝟙 C) (g := F ≫ G) H G
    have h₂ := homotopyClass₂_postcomp (f := G ≫ F) (g := 𝟙 D) J G
    -- The strict unitors are definitional for QCat.
    refine Eq.trans ?_ (Strict.rightUnitor_hom_comp_leftUnitor_inv G).symm
    -- The bicategory and underlying category instances agree after unfolding.
    erw [rightZigzag_eq, associator_inv_eq_id, ← h₁, ← h₂]
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans hr

open Bicategory in
/-- The unit of `CategoryTheory.Bicategory.Adjunction.ofHomotopies` is represented by the first
homotopy. -/
@[simp]
lemma ofHomotopies_unit {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (H : Homotopy (𝟙 C.obj) (F.hom ≫ G.hom)) (J : Homotopy (G.hom ≫ F.hom) (𝟙 D.obj)) (hl) (hr) :
    (ofHomotopies (F := F) (G := G) H J hl hr).unit =
      homotopyClass₂ (f := 𝟙 C) (g := F ≫ G) H :=
  (rfl)

open Bicategory in
/-- The counit of `CategoryTheory.Bicategory.Adjunction.ofHomotopies` is represented by the second
homotopy. -/
@[simp]
lemma ofHomotopies_counit {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (H : Homotopy (𝟙 C.obj) (F.hom ≫ G.hom)) (J : Homotopy (G.hom ≫ F.hom) (𝟙 D.obj)) (hl) (hr) :
    (ofHomotopies (F := F) (G := G) H J hl hr).counit =
      homotopyClass₂ (f := G ≫ F) (g := 𝟙 D) J :=
  (rfl)

end CategoryTheory.Bicategory.Adjunction
