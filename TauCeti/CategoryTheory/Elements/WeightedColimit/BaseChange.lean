/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.HasLimits

/-!
# Maps of weighted colimits across a change of category

A natural transformation of weights and a compatible natural transformation of
presheaves induce a map on their weighted colimits when the weights and presheaves
are defined on different categories. The map sends an inclusion to the
corresponding inclusion with the new weight and coefficient object.

The construction supplies the transition maps for the arrow diagram in the
section comparison of [Stacks Project, Lemma 7.18.4](https://stacks.math.columbia.edu/tag/09YN).
-/

public noncomputable section

namespace CategoryTheory.Functor.Elements

open CategoryTheory.Limits Opposite

universe w

variable {C D E A : Type*} [Category* C] [Category* D] [Category* E] [Category* A]
variable {W : C ⥤ Type w} {V : D ⥤ Type w} {U : E ⥤ Type w}
variable {P : Cᵒᵖ ⥤ A} {Q : Dᵒᵖ ⥤ A} {R : Eᵒᵖ ⥤ A}

/-- Maps of weights and presheaves over a base functor induce a comparison of
weighted colimits. -/
def mapWeightedColimit [HasColimit ((π W).op ⋙ P)] [HasColimit ((π V).op ⋙ Q)]
    (F : C ⥤ D) (α : W ⟶ F ⋙ V) (φ : P ⟶ F.op ⋙ Q) :
    colimit ((π W).op ⋙ P) ⟶ colimit ((π V).op ⋙ Q) :=
  colimit.desc ((π W).op ⋙ P) <|
    (Cocone.precompose (whiskerLeft (π W).op φ ≫
      whiskerRight (NatIso.op (mapElementsAlongProjectionIso F α)).hom Q)).obj
      ((colimit.cocone ((π V).op ⋙ Q)).whisker (mapElementsAlong F α).op)

/-- The weighted colimit map acts on each colimit inclusion by the presheaf map
followed by the inclusion of the corresponding element. -/
@[reassoc]
theorem ι_mapWeightedColimit [HasColimit ((π W).op ⋙ P)] [HasColimit ((π V).op ⋙ Q)]
    (F : C ⥤ D) (α : W ⟶ F ⋙ V) (φ : P ⟶ F.op ⋙ Q) (a : W.Elementsᵒᵖ) :
    colimit.ι ((π W).op ⋙ P) a ≫ mapWeightedColimit F α φ =
      φ.app (op a.unop.obj) ≫ colimit.ι ((π V).op ⋙ Q)
        (op (V.elementsMk (F.obj a.unop.obj) (α.app a.unop.obj a.unop.val))) := by
  unfold mapWeightedColimit
  rw [colimit.ι_desc (F := (π W).op ⋙ P)]
  simp only [Cocone.precompose_obj_ι, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    Cocone.whisker_ι, NatIso.op_hom, NatTrans.op_app,
    mapElementsAlongProjectionIso_hom_app, Category.assoc]
  let e := congrArg op (mapElementsAlong_obj F α a.unop)
  have h := colimit.w ((π V).op ⋙ Q) (eqToHom e.symm)
  have hp : ((π V).op ⋙ Q).map (eqToHom e.symm) =
      Q.map (eqToHom (congrArg (fun x : V.Elements ↦ op x.obj)
        (mapElementsAlong_obj F α a.unop)).symm) := by
    rw [Functor.comp_map, eqToHom_map]
  rw [hp] at h
  simp only [eqToHom_op]
  exact congrArg (φ.app (op a.unop.obj) ≫ ·) h

/-- Along the identity functor, the weighted colimit map sends the inclusion at an element `x` of
the weight to the map of presheaves followed by the inclusion at the image of `x`. -/
@[reassoc (attr := simp)]
theorem _root_.CategoryTheory.NatTrans.ι_mapWeightedColimit_id {W V : C ⥤ Type w} {P Q : Cᵒᵖ ⥤ A}
    [HasColimit ((π W).op ⋙ P)] [HasColimit ((π V).op ⋙ Q)] (α : W ⟶ V) (φ : P ⟶ Q)
    (a : W.Elementsᵒᵖ) :
    colimit.ι ((π W).op ⋙ P) a ≫
        mapWeightedColimit (W := W) (V := V) (P := P) (Q := Q) (𝟭 C) α φ =
      φ.app (op a.unop.obj) ≫
        colimit.ι ((π V).op ⋙ Q) (op (V.elementsMk a.unop.obj (α.app a.unop.obj a.unop.val))) :=
  ι_mapWeightedColimit (𝟭 C) α φ a

/-- Over the identity functor, maps of weighted colimits compose pointwise in both inputs. -/
@[reassoc]
theorem _root_.CategoryTheory.NatTrans.mapWeightedColimit_id_comp_mapWeightedColimit_id
    {W V U : C ⥤ Type w} {P Q R : Cᵒᵖ ⥤ A}
    [HasColimit ((π W).op ⋙ P)] [HasColimit ((π V).op ⋙ Q)] [HasColimit ((π U).op ⋙ R)]
    (α : W ⟶ V) (β : V ⟶ U) (φ : P ⟶ Q) (ψ : Q ⟶ R) :
    mapWeightedColimit (W := W) (V := V) (P := P) (Q := Q) (𝟭 C) α φ ≫
      mapWeightedColimit (W := V) (V := U) (P := Q) (Q := R) (𝟭 C) β ψ =
      mapWeightedColimit (W := W) (V := U) (P := P) (Q := R) (𝟭 C) (α ≫ β) (φ ≫ ψ) := by
  apply colimit.hom_ext
  intro a
  simp

/-- With identity base and identity transformations the weighted colimit map is the identity. -/
@[simp]
theorem mapWeightedColimit_id [HasColimit ((π W).op ⋙ P)] :
    mapWeightedColimit (𝟭 C) (𝟙 W) (𝟙 P) = 𝟙 _ := by
  apply colimit.hom_ext
  intro a
  rw [ι_mapWeightedColimit]
  -- Identity components leave the original element, whose reconstruction is definitional.
  change 𝟙 _ ≫ colimit.ι ((π W).op ⋙ P) a =
    colimit.ι ((π W).op ⋙ P) a ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- Maps of weighted colimits respect composition of base functors and both
natural transformations. -/
@[reassoc]
theorem mapWeightedColimit_comp
    [HasColimit ((π W).op ⋙ P)] [HasColimit ((π V).op ⋙ Q)] [HasColimit ((π U).op ⋙ R)]
    (F : C ⥤ D) (G : D ⥤ E)
    (α : W ⟶ F ⋙ V) (β : V ⟶ G ⋙ U)
    (φ : P ⟶ F.op ⋙ Q) (ψ : Q ⟶ G.op ⋙ R) :
    mapWeightedColimit F α φ ≫ mapWeightedColimit G β ψ =
      mapWeightedColimit (F ⋙ G) (α ≫ whiskerLeft F β) (φ ≫ whiskerLeft F.op ψ) := by
  apply colimit.hom_ext
  intro a
  rw [ι_mapWeightedColimit_assoc, ι_mapWeightedColimit, ι_mapWeightedColimit]
  simp only [NatTrans.comp_app, whiskerLeft_app, Category.assoc]
  rfl

/-- Transporting the coefficient map and the weight map along the same base
transformation induces the same map of weighted colimits. -/
theorem mapWeightedColimit_congr_base
    [HasColimit ((π W).op ⋙ P)] [HasColimit ((π V).op ⋙ Q)]
    {F G : C ⥤ D} (e : F ⟶ G) (α : W ⟶ F ⋙ V) (φ : P ⟶ G.op ⋙ Q) :
    mapWeightedColimit F α (φ ≫ whiskerRight (NatTrans.op e) Q) =
      mapWeightedColimit G (α ≫ whiskerRight e V) φ := by
  apply colimit.hom_ext
  intro a
  rw [ι_mapWeightedColimit, ι_mapWeightedColimit]
  let X := a.unop.obj
  let x := V.elementsMk (F.obj X) (α.app X a.unop.val)
  let y := V.elementsMk (G.obj X) (V.map (e.app X) (α.app X a.unop.val))
  let f : x ⟶ y := ⟨e.app X, rfl⟩
  let ι := colimit.ι ((π V).op ⋙ Q)
  have h : Q.map (e.app X).op ≫ ι (op x) = ι (op y) :=
    colimit.w ((π V).op ⋙ Q) f.op
  -- Expanding the whiskered components identifies the two legs with the element arrow f.
  change (φ.app (op X) ≫ Q.map (e.app X).op) ≫ ι (op x) =
    φ.app (op X) ≫ ι (op y)
  exact (Category.assoc _ _ _).trans (congrArg (φ.app (op X) ≫ ·) h)

end CategoryTheory.Functor.Elements
