/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Triangle
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Whiskering

/-!
# Adjunctions on functor quasicategories

An adjunction induces adjunctions by postcomposition and precomposition.
The latter exchanges the two adjoints. We lift the triangle identities by acting
on the corresponding edges of the whole functor simplicial set.
-/

public section

universe u

open CategoryTheory SSet SSet.QCat SSet.Homotopy MonoidalClosed Simplicial

namespace SSet

/-- Whiskering a pair of edge classes whose composite is the identity
preserves this relation, regardless of how the endpoints are presented. -/
lemma Edge.homMk_comp_eq_id_map {X Y : SSet.{u}} {x y : X _⦋0⦌}
    {e : Edge x y} {e' : Edge y x} (h : HomotopyCategory.homMk e ≫
      HomotopyCategory.homMk e' = 𝟙 _) (p : X ⟶ Y)
    {a b : Y _⦋0⦌} {d : Edge a b} {d' : Edge b a}
    (hd : d.edge = p.app _ e.edge) (hd' : d'.edge = p.app _ e'.edge) :
    HomotopyCategory.homMk d ≫ HomotopyCategory.homMk d' = 𝟙 _ := by
  have ha : p.app _ x = a := (e.map p).src_eq.symm.trans (by
    rw [← d.src_eq, Edge.map_edge, hd])
  have hb : p.app _ y = b := (e.map p).tgt_eq.symm.trans (by
    rw [← d.tgt_eq, Edge.map_edge, hd])
  subst a b
  have h' := congrArg (mapHomotopyCategory p).map h
  rw [Functor.map_comp, CategoryTheory.Functor.map_id, mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk] at h'
  rw [show d = e.map p from Edge.ext hd, show d' = e'.map p from Edge.ext hd']
  exact h'

private noncomputable def transport {X Y : SSet.{u}} {f g f' g' : X ⟶ Y}
    (H : Homotopy f g) (hf : f = f') (hg : g = g') : Homotopy f' g' :=
  hf ▸ hg ▸ H

private lemma transport_edge {X Y : SSet.{u}} {f g f' g' : X ⟶ Y}
    (H : Homotopy f g) (hf : f = f') (hg : g = g') :
    ((ihomEdgeEquiv _ _).symm (transport H hf hg)).edge =
      ((ihomEdgeEquiv _ _).symm H).edge := by
  subst f' g'
  rfl

private lemma pre_postcomp {X Y Z K : SSet.{u}} {f g : X ⟶ Y} (H : Homotopy f g)
    {a b : (ihom Y).obj K ⟶ (ihom X).obj K}
    (ha : (pre f).app K = a) (hb : (pre g).app K = b) (p : Z ⟶ X) :
    ((ihomEdgeEquiv _ _).symm
      ((transport (H.ihomPre K) ha hb).postcomp ((pre p).app K))).edge =
      (SSet.ihomPre K Z Y).app _ ((ihomEdgeEquiv _ _).symm (H.precomp p)).edge := by
  erw [postcomp_edge, transport_edge, ihomPre_edge, precomp_edge]
  exact congrArg (fun t ↦ t.app _ ((ihomEdgeEquiv _ _).symm H).edge)
    (pre_app_ihomPre K p Y).symm

private lemma pre_precomp {X Y Z K : SSet.{u}} {f g : X ⟶ Y} (H : Homotopy f g)
    {a b : (ihom Y).obj K ⟶ (ihom X).obj K}
    (ha : (pre f).app K = a) (hb : (pre g).app K = b) (p : Y ⟶ Z) :
    ((ihomEdgeEquiv _ _).symm
      ((transport (H.ihomPre K) ha hb).precomp ((pre p).app K))).edge =
      (SSet.ihomPre K X Z).app _ ((ihomEdgeEquiv _ _).symm (H.postcomp p)).edge := by
  erw [precomp_edge, transport_edge, ihomPre_edge, postcomp_edge]
  exact congrArg (fun t ↦ t.app _ ((ihomEdgeEquiv _ _).symm H).edge)
    (ihom_map_ihomPre K X p).symm

namespace QCat

/-- Functors from a simplicial set to a quasicategory, bundled as a quasicategory. -/
abbrev diagrams (K : SSet.{u}) (A : QCat.{u}) : QCat.{u} :=
  ⟨(ihom K).obj A.obj, inferInstance⟩

variable {A B : QCat.{u}}

/-- Postcomposition with a functor. -/
noncomputable abbrev postcomposition (K : SSet.{u}) (F : A ⟶ B) :
    diagrams K A ⟶ diagrams K B :=
  ObjectProperty.homMk ((ihom K).map F.hom)

/-- Precomposition with a functor. -/
noncomputable abbrev precomposition (E : QCat.{u}) (F : A ⟶ B) :
    diagrams B.obj E ⟶ diagrams A.obj E :=
  ObjectProperty.homMk ((pre F.hom).app E.obj)

end QCat

end SSet

namespace CategoryTheory.Bicategory.Adjunction

variable {A B : QCat.{u}} {F : A ⟶ B} {G : B ⟶ A}

open Bicategory in
/-- Construct an adjunction from homotopies satisfying both triangles on edge classes. -/
noncomputable def ofHomotopies
    (H : Homotopy (𝟙 A.obj) (F.hom ≫ G.hom)) (J : Homotopy (G.hom ≫ F.hom) (𝟙 B.obj))
    (hl : homotopyClass₂ (f := F) (g := F ≫ G ≫ F) (H.postcomp F.hom) ≫
      homotopyClass₂ (f := F ≫ G ≫ F) (g := F) (J.precomp F.hom) = 𝟙 F)
    (hr : homotopyClass₂ (f := G) (g := G ≫ F ≫ G) (H.precomp G.hom) ≫
      homotopyClass₂ (f := G ≫ F ≫ G) (g := G) (J.postcomp G.hom) = 𝟙 G) :
    Bicategory.Adjunction F G where
  unit := homotopyClass₂ H
  counit := homotopyClass₂ J
  left_triangle := by
    have h₁ := homotopyClass₂_postcomp (f := 𝟙 A) (g := F ≫ G) H F
    have h₂ := homotopyClass₂_precomp (f := G ≫ F) (g := 𝟙 B) J F
    erw [leftZigzag_eq, associator_hom_eq_id, ← h₁, ← h₂,
      Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      eqToHom_trans]
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans hl
  right_triangle := by
    have h₁ := homotopyClass₂_precomp (f := 𝟙 A) (g := F ≫ G) H G
    have h₂ := homotopyClass₂_postcomp (f := G ≫ F) (g := 𝟙 B) J G
    erw [rightZigzag_eq, associator_inv_eq_id, ← h₁, ← h₂,
      Strict.rightUnitor_eqToIso, Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      eqToHom_trans]
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans hr

/-- Postcomposition by the left and right adjoints again forms an adjunction,
for diagrams of any simplicial shape. -/
noncomputable def postcompose (adj : Bicategory.Adjunction F G) (K : SSet.{u}) :
    Bicategory.Adjunction (postcomposition K F) (postcomposition K G) := by
  classical
  let H := (homotopyClass₂_surjective adj.unit).choose
  let J := (homotopyClass₂_surjective adj.counit).choose
  have hH := (homotopyClass₂_surjective adj.unit).choose_spec
  have hJ := (homotopyClass₂_surjective adj.counit).choose_spec
  refine ofHomotopies (H.ihomPost K) (J.ihomPost K) ?_ ?_
  · apply (homotopyClass₂_comp_eq_id_iff _ _).2
    have h := (homotopyClass₂_comp_eq_id_iff _ _).1
      (adj.left_triangle_homotopyClass₂ H J hH hJ)
    refine Edge.homMk_comp_eq_id_map h (SSet.ihomPost K _ _) ?_ ?_
    · erw [← ihomPost_postcomp K H F.hom]
      exact ihomPost_edge K (H.postcomp F.hom)
    · erw [← ihomPost_precomp K J F.hom]
      exact ihomPost_edge K (J.precomp F.hom)
  · apply (homotopyClass₂_comp_eq_id_iff _ _).2
    have h := (homotopyClass₂_comp_eq_id_iff _ _).1
      (adj.right_triangle_homotopyClass₂ H J hH hJ)
    refine Edge.homMk_comp_eq_id_map h (SSet.ihomPost K _ _) ?_ ?_
    · erw [← ihomPost_precomp K H G.hom]
      exact ihomPost_edge K (H.precomp G.hom)
    · erw [← ihomPost_postcomp K J G.hom]
      exact ihomPost_edge K (J.postcomp G.hom)

/-- In the first variable, precomposition by the right adjoint is left adjoint
to precomposition by the left adjoint. -/
noncomputable def precompose (adj : Bicategory.Adjunction F G) (E : QCat.{u}) :
    Bicategory.Adjunction (precomposition E G) (precomposition E F) := by
  classical
  let K := E.obj
  let H := (homotopyClass₂_surjective adj.unit).choose
  let J := (homotopyClass₂_surjective adj.counit).choose
  have hH := (homotopyClass₂_surjective adj.unit).choose_spec
  have hJ := (homotopyClass₂_surjective adj.counit).choose_spec
  have hi (X : SSet.{u}) : (pre (𝟙 X)).app K = 𝟙 _ := by rw [pre_id]; rfl
  have hf : (pre (F ≫ G).hom).app K = (pre G.hom).app K ≫ (pre F.hom).app K :=
    NatTrans.congr_app (pre_map F.hom G.hom) K
  have hg : (pre (G ≫ F).hom).app K = (pre F.hom).app K ≫ (pre G.hom).app K :=
    NatTrans.congr_app (pre_map G.hom F.hom) K
  refine ofHomotopies (transport (H.ihomPre K) (hi A.obj) hf)
    (transport (J.ihomPre K) hg (hi B.obj)) ?_ ?_
  · apply (homotopyClass₂_comp_eq_id_iff _ _).2
    have h := (homotopyClass₂_comp_eq_id_iff _ _).1
      (adj.right_triangle_homotopyClass₂ H J hH hJ)
    refine Edge.homMk_comp_eq_id_map h (SSet.ihomPre K _ _) ?_ ?_
    · exact pre_postcomp H (hi A.obj) hf G.hom
    · exact pre_precomp J hg (hi B.obj) G.hom
  · apply (homotopyClass₂_comp_eq_id_iff _ _).2
    have h := (homotopyClass₂_comp_eq_id_iff _ _).1
      (adj.left_triangle_homotopyClass₂ H J hH hJ)
    refine Edge.homMk_comp_eq_id_map h (SSet.ihomPre K _ _) ?_ ?_
    · exact pre_precomp H (hi A.obj) hf F.hom
    · exact pre_postcomp J hg (hi B.obj) F.hom

end CategoryTheory.Bicategory.Adjunction
