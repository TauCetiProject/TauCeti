/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Category.Cat.Op
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

import Mathlib.CategoryTheory.Limits.Final

/-! # Hom families and comma categories for Kan extensions -/

public section

open CategoryTheory Opposite

namespace CategoryTheory.Functor.Elements

universe u v u' v' w

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- A natural isomorphism of weights induces an equivalence of their opposite
categories of elements, compatible with the projection to the source. -/
def oppositeElementsEquivCompπIso {W W' : C ⥤ Type w} (e : W ≅ W') :
    (Cat.equivOfIso ((Functor.elementsFunctor ⋙ Cat.opFunctor).mapIso e)).functor ⋙ (π W').op ≅
      (π W).op :=
  (NatIso.op e.hom.mapElementsCompπIso).symm

/-- The projection comparison has identity components on the underlying source objects. -/
@[simp]
theorem oppositeElementsEquivCompπIso_inv_app {W W' : C ⥤ Type w} (e : W ≅ W')
    (z : W.Elementsᵒᵖ) : (oppositeElementsEquivCompπIso e).inv.app z = 𝟙 (op z.unop.obj) := by
  unfold oppositeElementsEquivCompπIso
  rfl

/-- The equivalence induced by an isomorphism of weights retains the underlying morphism
in the opposite source category. -/
@[simp]
theorem oppositeElementsEquiv_comp_π_map
    {V W : C ⥤ Type w} (e : V ≅ W) {x y : V.Elementsᵒᵖ} (g : x ⟶ y) :
    ((Cat.equivOfIso ((Functor.elementsFunctor ⋙ Cat.opFunctor).mapIso e)).functor ⋙
      (π W).op).map g = (π V).op.map g := by
  have h := (oppositeElementsEquivCompπIso e).inv.naturality g
  erw [oppositeElementsEquivCompπIso_inv_app, oppositeElementsEquivCompπIso_inv_app,
    Category.comp_id, Category.id_comp] at h
  exact h.symm

/-- Elements of the family of maps from `X` to the values of `F` are structured arrows. -/
def coyonedaStructuredArrowEquiv (F : C ⥤ D) (X : D) :
    (F ⋙ coyoneda.obj (op X)).Elements ≌ StructuredArrow X F where
  functor :=
    { obj z := StructuredArrow.mk (Y := z.obj) z.val
      map f := StructuredArrow.homMk f.hom f.map_val }
  inverse :=
    { obj z := (F ⋙ coyoneda.obj (op X)).elementsMk z.right z.hom
      map f := homMk f.right (StructuredArrow.w f) }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The opposite elements of a Hom family are the comma category indexing pointwise left Kan
extension along the opposite functor. -/
def coyonedaCostructuredArrowEquiv (F : C ⥤ D) (X : D) :
    (F ⋙ coyoneda.obj (op X)).Elementsᵒᵖ ≌ CostructuredArrow F.op (op X) :=
  (coyonedaStructuredArrowEquiv F X).op.trans (structuredArrowOpEquivalence F X)

/-- The comma comparison commutes with projection to the source of the Kan extension. -/
def coyonedaCostructuredArrowEquivCompProj (F : C ⥤ D) (X : D) :
    (coyonedaCostructuredArrowEquiv F X).functor ⋙ CostructuredArrow.proj F.op (op X) ≅
      (π (F ⋙ coyoneda.obj (op X))).op := Iso.refl _

end CategoryTheory.Functor.Elements

namespace CategoryTheory.Functor.LeftExtension.IsPointwiseLeftKanExtensionAt

open Limits

universe u v u' v'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {A : Type*} [Category* A] {F : C ⥤ D} {P : Cᵒᵖ ⥤ A} {X : D}
  {E : LeftExtension F.op P}

/-- The pointwise left Kan extension along the opposite functor is computed by the
opposite category of elements of the corresponding Hom family. -/
noncomputable def isoColimitHomElements (h : E.IsPointwiseLeftKanExtensionAt (op X))
    [HasColimit (CostructuredArrow.proj F.op (op X) ⋙ P)]
    [HasColimit ((Elements.π (F ⋙ coyoneda.obj (op X))).op ⋙ P)] :
    E.right.obj (op X) ≅ colimit ((Elements.π (F ⋙ coyoneda.obj (op X))).op ⋙ P) :=
  h.isoColimit ≪≫
    (Functor.Final.colimitIso (Elements.coyonedaCostructuredArrowEquiv F X).functor
      (CostructuredArrow.proj F.op (op X) ⋙ P)).symm ≪≫
    HasColimit.isoOfNatIso
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (Elements.coyonedaCostructuredArrowEquivCompProj F X) P)

/-- Each element contributes the corresponding left Kan extension structure map. -/
@[reassoc (attr := simp)]
theorem ι_isoColimitHomElements_inv (h : E.IsPointwiseLeftKanExtensionAt (op X))
    [HasColimit (CostructuredArrow.proj F.op (op X) ⋙ P)]
    [HasColimit ((Elements.π (F ⋙ coyoneda.obj (op X))).op ⋙ P)]
    (a : (F ⋙ coyoneda.obj (op X)).Elementsᵒᵖ) :
    colimit.ι ((Elements.π (F ⋙ coyoneda.obj (op X))).op ⋙ P) a ≫
        h.isoColimitHomElements.inv =
      E.hom.app (op a.unop.obj) ≫ E.right.map a.unop.val.op := by
  simp only [isoColimitHomElements, Iso.trans_inv, Category.assoc,
    HasColimit.ι_isoOfNatIso_inv_assoc]
  simp only [Iso.symm_inv, Functor.Final.ι_colimitIso_hom_assoc, h.ι_isoColimit_inv]
  -- Projection of the comma object recovers its original source, and its arrow is the
  -- opposite of the element. The comparison with this projection has identity components.
  unfold Elements.coyonedaCostructuredArrowEquivCompProj
  change (P.map (𝟙 (op a.unop.obj)) ≫ 𝟙 _) ≫
    (E.hom.app (op a.unop.obj) ≫ E.right.map a.unop.val.op) = _
  simp

end CategoryTheory.Functor.LeftExtension.IsPointwiseLeftKanExtensionAt
