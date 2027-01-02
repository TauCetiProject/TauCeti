/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Whiskering on functor simplicial sets

Both actions on the functor simplicial set commute with whiskering
on either side and transport relations between classes of natural transformations.
These properties let one lift a unit and a counit to functor quasicategories.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial

universe u

namespace SSet

variable (K : SSet.{u}) {X Y Z : SSet.{u}}

/-- The action of `Fun(K, -)` on internal homs. -/
noncomputable def ihomPost (X Y : SSet.{u}) :
    (ihom X).obj Y ⟶ (ihom ((ihom K).obj X)).obj ((ihom K).obj Y) :=
  (pre ((ihom.ev K).app X)).app Y ≫ (ihomCurryIso K _ Y).hom

lemma ihomPost_app_symm (f : X ⟶ Y) :
    (ihomPost K X Y).app _ ((ihomObj₀Equiv X Y).symm f) =
      (ihomObj₀Equiv _ _).symm ((ihom K).map f) := by
  erw [ihomPost, NatTrans.comp_app_apply, pre_app_app_ihomObj₀Equiv_symm,
    ihomCurryIso_hom, Equiv.eq_symm_apply, ihomObj₀Equiv_ihomCurry_app, Equiv.apply_symm_apply]
  apply uncurry_injective
  rw [uncurry_curry, uncurry_ihom_map]

lemma pre_app_ihomPost (f : X ⟶ Y) (Z : SSet.{u}) :
    (pre f).app Z ≫ ihomPost K X Z =
      ihomPost K Y Z ≫ (pre ((ihom K).map f)).app ((ihom K).obj Z) := by
  rw [ihomPost, ihomPost, Category.assoc, ← pre_whiskerLeft_app_comp_ihomCurryIso_hom,
    ← Category.assoc, ← NatTrans.comp_app, ← pre_map, ← Category.assoc, ← NatTrans.comp_app,
    ← pre_map, ihom.ev_naturality]

lemma ihom_map_ihomPost (X : SSet.{u}) (f : Y ⟶ Z) :
    (ihom X).map f ≫ ihomPost K X Z =
      ihomPost K X Y ≫ (ihom ((ihom K).obj X)).map ((ihom K).map f) := by
  rw [ihomPost, ihomPost, ← Category.assoc, NatTrans.naturality, Category.assoc, Category.assoc]
  congr 1

/-- The action of `Fun(-, K)` on internal homs. -/
noncomputable def ihomPre (X Y : SSet.{u}) :
    (ihom X).obj Y ⟶ (ihom ((ihom Y).obj K)).obj ((ihom X).obj K) :=
  curry ((β_ _ _).hom ≫ MonoidalClosed.comp X Y K)

lemma pre_app_ihomPre (f : X ⟶ Y) (Z : SSet.{u}) :
    (pre f).app Z ≫ ihomPre K X Z =
      ihomPre K Y Z ≫ (ihom ((ihom Z).obj K)).map ((pre f).app K) := by
  rfl

lemma ihom_map_ihomPre (X : SSet.{u}) (f : Y ⟶ Z) :
    (ihom X).map f ≫ ihomPre K X Z =
      ihomPre K X Y ≫ (pre ((pre f).app K)).app ((ihom X).obj K) := by
  rfl

namespace Homotopy

variable {f g : X ⟶ Y}

/-- Whisker a natural transformation by the entire functor simplicial set. -/
noncomputable def ihomPost (H : Homotopy f g) :
    Homotopy ((ihom K).map f) ((ihom K).map g) :=
  ihomEdgeEquiv _ _ ((((ihomEdgeEquiv _ _).symm H).map (SSet.ihomPost K X Y)).ofEq
    (ihomPost_app_symm K f) (ihomPost_app_symm K g))

lemma ihomPost_edge (H : Homotopy f g) :
    ((ihomEdgeEquiv _ _).symm (H.ihomPost K)).edge =
      (SSet.ihomPost K X Y).app _ ((ihomEdgeEquiv _ _).symm H).edge := by
  rw [ihomPost, Equiv.symm_apply_apply]
  rfl

lemma precomp_edge (H : Homotopy f g) (p : Z ⟶ X) :
    ((ihomEdgeEquiv _ _).symm (H.precomp p)).edge =
      ((pre p).app Y).app _ ((ihomEdgeEquiv _ _).symm H).edge := by
  erw [ihomEdgeEquiv_symm_apply_edge, ihomEdgeEquiv_symm_apply_edge,
    precomp_h, ← curry_pre_app, yonedaEquiv_comp]


lemma postcomp_edge (H : Homotopy f g) (p : Y ⟶ Z) :
    ((ihomEdgeEquiv _ _).symm (H.postcomp p)).edge =
      ((ihom X).map p).app _ ((ihomEdgeEquiv _ _).symm H).edge := by
  erw [ihomEdgeEquiv_symm_apply_edge, postcomp_h, ihom_map_app_ihomEdgeEquiv_symm_edge]

/-- Precompose by a natural transformation on the entire functor simplicial set. -/
noncomputable def ihomPre (H : Homotopy f g) :
    Homotopy ((pre f).app K) ((pre g).app K) :=
  ihomEdgeEquiv _ _ ((((ihomEdgeEquiv _ _).symm H).map (SSet.ihomPre K X Y)).ofEq
    (curry_braiding_comp_app_ihomObj₀Equiv_symm f)
    (curry_braiding_comp_app_ihomObj₀Equiv_symm g))

lemma ihomPre_edge (H : Homotopy f g) :
    ((ihomEdgeEquiv _ _).symm (H.ihomPre K)).edge =
      (SSet.ihomPre K X Y).app _ ((ihomEdgeEquiv _ _).symm H).edge := by
  rw [ihomPre, Equiv.symm_apply_apply]
  rfl

lemma ihomPost_precomp (H : Homotopy f g) (p : Z ⟶ X) :
    (H.precomp p).ihomPost K = (H.ihomPost K).precomp ((ihom K).map p) := by
  apply (ihomEdgeEquiv _ _).symm.injective
  ext
  refine (ihomPost_edge K _).trans (Eq.trans ?_ (precomp_edge (H.ihomPost K) ((ihom K).map p)).symm)
  erw [precomp_edge, ihomPost_edge]
  exact congrArg (fun t ↦ t.app _ ((ihomEdgeEquiv _ _).symm H).edge) (pre_app_ihomPost K p Y)

lemma ihomPost_postcomp (H : Homotopy f g) (p : Y ⟶ Z) :
    (H.postcomp p).ihomPost K = (H.ihomPost K).postcomp ((ihom K).map p) := by
  apply (ihomEdgeEquiv _ _).symm.injective
  ext
  refine (ihomPost_edge K _).trans (Eq.trans ?_
    (postcomp_edge (H.ihomPost K) ((ihom K).map p)).symm)
  erw [postcomp_edge, ihomPost_edge]
  rfl

lemma ihomPre_precomp (H : Homotopy f g) (p : Z ⟶ X) :
    (H.precomp p).ihomPre K = (H.ihomPre K).postcomp ((pre p).app K) := by
  apply (ihomEdgeEquiv _ _).symm.injective
  ext
  refine (ihomPre_edge K _).trans (Eq.trans ?_ (postcomp_edge (H.ihomPre K) ((pre p).app K)).symm)
  erw [precomp_edge, ihomPre_edge]
  rfl

lemma ihomPre_postcomp (H : Homotopy f g) (p : Y ⟶ Z) :
    (H.postcomp p).ihomPre K = (H.ihomPre K).precomp ((pre p).app K) := by
  apply (ihomEdgeEquiv _ _).symm.injective
  ext
  refine (ihomPre_edge K _).trans (Eq.trans ?_ (precomp_edge (H.ihomPre K) ((pre p).app K)).symm)
  erw [postcomp_edge, ihomPre_edge]
  rfl

end Homotopy

end SSet
