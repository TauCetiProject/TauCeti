/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.AccessibleFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Limit
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.HomotopyCategory
public import TauCeti.CategoryTheory.Bicategory.Adjunction.HomDuality

/-!
# Taking adjoints on homotopy categories of functor quasicategories

The homotopy category of the full functor quasicategory on accessible right adjoints
is dual to the one on functors admitting accessible right adjoints. Both are defined
without hypotheses of presentability. In particular the left side of an adjunction
here must admit an accessible right adjoint, a condition stronger a priori than
preservation of small colimits.
-/

public section

open CategoryTheory Bicategory Opposite Simplicial MonoidalClosed

universe w u

namespace SSet.QCat

open HomotopyCategory

variable (C D : QCat.{u})

/-- Functors admitting accessible right adjoints. -/
abbrev admitsAccessibleRightAdjoint : ObjectProperty (C ⟶ D) :=
  Adj.leftClass (a := ⟨C⟩) (b := ⟨D⟩) (fun G ↦ IsAccessibleFunctor.{w} G.hom)

/-- Accessible functors admitting left adjoints. -/
abbrev isAccessibleRightAdjoint : ObjectProperty (D ⟶ C) :=
  Adj.rightClass (a := ⟨C⟩) (b := ⟨D⟩) (fun G ↦ IsAccessibleFunctor.{w} G.hom)

/-- Taking adjoints reverses 2-morphisms and gives an equivalence of the homotopy
categories of the two full functor quasicategories. -/
noncomputable def adjointHomotopyCategoryDuality :
    (fullFunctorCategory (admitsAccessibleRightAdjoint.{w} C D) : SSet).HomotopyCategory ≌
      (fullFunctorCategory (isAccessibleRightAdjoint.{w} C D) : SSet).HomotopyCategoryᵒᵖ :=
  (fullFunctorCategoryEquivalence _).trans
    ((Adj.homDuality (a := ⟨C⟩) (b := ⟨D⟩)
      (fun G ↦ IsAccessibleFunctor.{w} G.hom)).trans (fullFunctorCategoryEquivalence _).symm.op)

variable {C D} {F : C ⟶ D} {G : D ⟶ C}

/-- Under the duality, the class of a left adjoint corresponds to the class
of its specified accessible right adjoint. -/
noncomputable def adjointHomotopyCategoryDualityObjIso (adj : Bicategory.Adjunction F G)
    [h : IsAccessibleFunctor.{w} G.hom] :
    (adjointHomotopyCategoryDuality.{w} C D).functor.obj
      (mk (fullFunctorVertex _ ⟨F, G, h, ⟨adj⟩⟩)) ≅
    op (mk (fullFunctorVertex (isAccessibleRightAdjoint.{w} C D)
      ⟨G, h, IsRightAdjoint.mk adj⟩)) := by
  let P : ObjectProperty (D ⟶ C) := fun G ↦ IsAccessibleFunctor.{w} G.hom
  let R := fullFunctorCategoryEquivalence (isAccessibleRightAdjoint.{w} C D)
  let A := Adj.homDuality (a := ⟨C⟩) (b := ⟨D⟩) P
  let l : (admitsAccessibleRightAdjoint.{w} C D).FullSubcategory := ⟨F, G, h, ⟨adj⟩⟩
  let r : (isAccessibleRightAdjoint.{w} C D).FullSubcategory := ⟨G, h, IsRightAdjoint.mk adj⟩
  exact R.symm.op.functor.mapIso (A.functor.mapIso (fullFunctorCategoryObjIso _ l) ≪≫
    Adj.homDualityObjIso P adj h) ≪≫
    (R.unitIso.app _ ≪≫ R.inverse.mapIso (fullFunctorCategoryObjIso _ r)).op

/-- Membership on the left implies preservation of all small colimits. -/
theorem preservesColimits_of_admitsAccessibleRightAdjoint {A B : QCat.{max w u}}
    {L : A ⟶ B} (h : admitsAccessibleRightAdjoint.{w} A B L) :
    PreservesColimitsOfSize.{w, u} L.hom := by
  obtain ⟨_, _, ⟨a⟩⟩ := h
  exact a.leftAdjoint_preservesColimits

end SSet.QCat
