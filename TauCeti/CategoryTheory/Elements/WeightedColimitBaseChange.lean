/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Elements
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

private def postcomposeBase (F : C ⥤ D) (V : D ⥤ Type w) :
    (F ⋙ V).Elements ⥤ V.Elements where
  obj a := V.elementsMk (F.obj a.obj) a.val
  map f := ⟨F.map f.hom, f.map_val⟩
  map_id _ := Hom.ext (F.map_id _)
  map_comp _ _ := Hom.ext (F.map_comp _ _)

/-- A natural transformation to a weight restricted along `F` induces a functor
on the categories of elements over `F`. -/
def mapElementsAlong (F : C ⥤ D) (α : W ⟶ F ⋙ V) : W.Elements ⥤ V.Elements :=
  α.mapElements ⋙ postcomposeBase F V

/-- A stage element is sent to its image under the weight transformation. -/
@[simp]
theorem mapElementsAlong_obj (F : C ⥤ D) (α : W ⟶ F ⋙ V) (a : W.Elements) :
    (mapElementsAlong F α).obj a = V.elementsMk (F.obj a.obj) (α.app a.obj a.val) := by
  unfold mapElementsAlong
  rfl

/-- Maps of weights and presheaves over a base functor induce a comparison of
weighted colimits. -/
def mapWeightedColimit [HasColimit ((π W).op ⋙ P)] [HasColimit ((π V).op ⋙ Q)]
    (F : C ⥤ D) (α : W ⟶ F ⋙ V) (φ : P ⟶ F.op ⋙ Q) :
    colimit ((π W).op ⋙ P) ⟶ colimit ((π V).op ⋙ Q) :=
  colimit.desc ((π W).op ⋙ P) {
    pt := colimit ((π V).op ⋙ Q)
    ι.app a := φ.app (op a.unop.obj) ≫ colimit.ι ((π V).op ⋙ Q)
      (op (V.elementsMk (F.obj a.unop.obj) (α.app a.unop.obj a.unop.val)))
    ι.naturality a b f := by
      let x (a : W.Elementsᵒᵖ) :=
        op (V.elementsMk (F.obj a.unop.obj) (α.app a.unop.obj a.unop.val))
      let ι := colimit.ι ((π V).op ⋙ Q)
      have hp := φ.naturality f.unop.hom.op
      change P.map f.unop.hom.op ≫ φ.app (op b.unop.obj) =
        φ.app (op a.unop.obj) ≫ Q.map (F.map f.unop.hom).op at hp
      have hι : Q.map (F.map f.unop.hom).op ≫ ι (x b) = ι (x a) :=
        colimit.w ((π V).op ⋙ Q) ((mapElementsAlong F α).op.map f)
      change P.map f.unop.hom.op ≫ φ.app (op b.unop.obj) ≫ ι (x b) =
        (φ.app (op a.unop.obj) ≫ ι (x a)) ≫ 𝟙 _
      exact (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ ι (x b)) hp).trans <|
          (Category.assoc _ _ _).trans <|
            (congrArg (φ.app (op a.unop.obj) ≫ ·) hι).trans (Category.comp_id _).symm }

/-- The weighted colimit map acts on each colimit inclusion by the presheaf map
followed by the inclusion of the corresponding element. -/
@[reassoc]
theorem ι_mapWeightedColimit [HasColimit ((π W).op ⋙ P)] [HasColimit ((π V).op ⋙ Q)]
    (F : C ⥤ D) (α : W ⟶ F ⋙ V) (φ : P ⟶ F.op ⋙ Q) (a : W.Elementsᵒᵖ) :
    colimit.ι ((π W).op ⋙ P) a ≫ mapWeightedColimit F α φ =
      φ.app (op a.unop.obj) ≫ colimit.ι ((π V).op ⋙ Q)
        (op (V.elementsMk (F.obj a.unop.obj) (α.app a.unop.obj a.unop.val))) := by
  unfold mapWeightedColimit
  exact colimit.ι_desc (F := (π W).op ⋙ P) _ a

/-- With identity base and identity transformations the weighted colimit map is the identity. -/
@[simp]
theorem mapWeightedColimit_id [HasColimit ((π W).op ⋙ P)] :
    mapWeightedColimit (𝟭 C) (𝟙 W) (𝟙 P) = 𝟙 _ := by
  apply colimit.hom_ext
  intro a
  rw [ι_mapWeightedColimit]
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
isomorphism induces the same map of weighted colimits. -/
theorem mapWeightedColimit_congr_base
    [HasColimit ((π W).op ⋙ P)] [HasColimit ((π V).op ⋙ Q)]
    {F G : C ⥤ D} (e : F ≅ G) (α : W ⟶ F ⋙ V) (φ : P ⟶ G.op ⋙ Q) :
    mapWeightedColimit F α (φ ≫ whiskerRight (NatTrans.op e.hom) Q) =
      mapWeightedColimit G (α ≫ whiskerRight e.hom V) φ := by
  apply colimit.hom_ext
  intro a
  rw [ι_mapWeightedColimit, ι_mapWeightedColimit]
  let X := a.unop.obj
  let x := V.elementsMk (F.obj X) (α.app X a.unop.val)
  let y := V.elementsMk (G.obj X) (V.map (e.hom.app X) (α.app X a.unop.val))
  let f : x ⟶ y := ⟨e.hom.app X, rfl⟩
  let ι := colimit.ι ((π V).op ⋙ Q)
  have h : Q.map (e.hom.app X).op ≫ ι (op x) = ι (op y) :=
    colimit.w ((π V).op ⋙ Q) f.op
  change (φ.app (op X) ≫ Q.map (e.hom.app X).op) ≫ ι (op x) =
    φ.app (op X) ≫ ι (op y)
  exact (Category.assoc _ _ _).trans (congrArg (φ.app (op X) ≫ ·) h)

end CategoryTheory.Functor.Elements
