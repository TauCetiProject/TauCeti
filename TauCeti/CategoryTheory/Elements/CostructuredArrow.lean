/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

import Mathlib.CategoryTheory.Limits.Final

/-! # Hom families and comma categories for Kan extensions -/

public section

open CategoryTheory Opposite

namespace CategoryTheory.Functor.Elements

universe u v u' v'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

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

end CategoryTheory.Functor.LeftExtension.IsPointwiseLeftKanExtensionAt
