/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Elements.CostructuredArrow
public import TauCeti.CategoryTheory.Elements.WeightedColimit.Basic

/-!
# The weighted computation of presheaf left Kan extension

The Hom weights identify the colimit formula at each object of the target as a
natural isomorphism of presheaves.
-/

public section

open CategoryTheory Opposite

namespace CategoryTheory.Functor.LeftExtension

open Limits

universe u v u' v'
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {A : Type*} [Category* A] {F : C ⥤ D} {P : Cᵒᵖ ⥤ A} {E : LeftExtension F.op P}
  [∀ W : C ⥤ Type v', HasColimitsOfShape W.Elementsᵒᵖ A]
  [∀ X : D, HasColimit (CostructuredArrow.proj F.op (op X) ⋙ P)]

/-- The computation by Hom weights is natural in the evaluation object. -/
noncomputable def weightedPresheafIso (h : E.IsPointwiseLeftKanExtension) :
    coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj F ⋙ Elements.colimitWithWeight P ≅
      E.right :=
  NatIso.ofComponents (fun X ↦ ((h X).isoColimitHomElements (X := X.unop)).symm)
    (fun {X Y} f ↦ by
      apply colimit.hom_ext
      intro a
      -- Both maps carry each generator to the Kan extension along the composite comma arrow.
      change colimit.ι _ a ≫ (Elements.colimitWithWeight P).map _ ≫
        (h Y).isoColimitHomElements.inv =
        colimit.ι _ a ≫ (h X).isoColimitHomElements.inv ≫ E.right.map f
      rw [Elements.ι_colimitWithWeight_map_assoc,
        IsPointwiseLeftKanExtensionAt.ι_isoColimitHomElements_inv,
        IsPointwiseLeftKanExtensionAt.ι_isoColimitHomElements_inv_assoc]
      rw [← E.right.map_comp]
      rfl)

/-- The weighted presheaf comparison sends a generator to the Kan unit at its
source, followed by the map induced by the corresponding Hom element. -/
@[reassoc (attr := simp)]
theorem ι_weightedPresheafIso_hom_app (h : E.IsPointwiseLeftKanExtension) (X : D)
    (a : (F ⋙ coyoneda.obj (op X)).Elementsᵒᵖ) :
    colimit.ι ((Elements.π (F ⋙ coyoneda.obj (op X))).op ⋙ P) a ≫
      (E.weightedPresheafIso h).hom.app (op X) =
    E.hom.app (op a.unop.obj) ≫ E.right.map a.unop.val.op := by
  unfold weightedPresheafIso
  exact (h (op X)).ι_isoColimitHomElements_inv a

end CategoryTheory.Functor.LeftExtension
