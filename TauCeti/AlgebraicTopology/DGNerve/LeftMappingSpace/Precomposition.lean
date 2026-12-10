/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGNerve.LeftMappingSpace.Basic
public import TauCeti.AlgebraicTopology.DGNerve.Quasicategory
public import TauCeti.AlgebraicTopology.Quasicategory.Postcomposition
public import TauCeti.CategoryTheory.DG.CochainComplex.HomotopyCategory

/-!
# Geometric precomposition on dg-nerve left mapping spaces

A cochain map `f : X' ⟶ X` determines a map from the left mapping space out of `X` to the one out
of `X'`. We construct it geometrically: pass to the opposite dg nerve, postcompose in its right
mapping space, and transport back through `leftMappingSpaceOpIso`.
-/

public section

open CategoryTheory Opposite Simplicial

namespace TauCeti

universe v u

open DGNerve

namespace dgNerve

variable {R : Type v} [CommRing R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

/-- The opposite dg-nerve edge induced by a cochain map. -/
noncomputable def geometricLeftPrecompEdge
    (X' X : CochainComplex C ℤ) (f : X' ⟶ X) :
    SSet.Edge (X := dgNerve R (CochainComplex C ℤ)ᵒᵖ)
      ((dgNerveEquiv R (CochainComplex C ℤ)ᵒᵖ).symm (op X))
      ((dgNerveEquiv R (CochainComplex C ℤ)ᵒᵖ).symm (op X')) :=
  edgeMk R (CochainComplex C ℤ)ᵒᵖ ⟨(cochainHomLinearEquivDGCycles R X' X f).val, by
    apply (mem_dgCycles (C := (CochainComplex C ℤ)ᵒᵖ) R).mpr
    rw [dgDifferential_op]
    exact (mem_dgCycles R).mp (cochainHomLinearEquivDGCycles R X' X f).property⟩

/-- Geometric precomposition on left mapping spaces, obtained from right-mapping-space
postcomposition in the opposite dg nerve. -/
noncomputable def geometricLeftPrecomp
    (X' X Y : CochainComplex C ℤ) (f : X' ⟶ X) :
    ((dgNerve R (CochainComplex C ℤ)).leftMappingSpace
      ((dgNerveEquiv R (CochainComplex C ℤ)).symm X)
      ((dgNerveEquiv R (CochainComplex C ℤ)).symm Y) : SSet) ⟶
    ((dgNerve R (CochainComplex C ℤ)).leftMappingSpace
      ((dgNerveEquiv R (CochainComplex C ℤ)).symm X')
      ((dgNerveEquiv R (CochainComplex C ℤ)).symm Y) : SSet) :=
  (leftMappingSpaceOpIso X Y).hom ≫
    SSet.opFunctor.map
      (SSet.rightMappingSpace.postcomp
        ((dgNerveEquiv R (CochainComplex C ℤ)ᵒᵖ).symm (op Y))
        (geometricLeftPrecompEdge X' X f)) ≫
    (leftMappingSpaceOpIso X' Y).inv

/-- The geometric map is precisely transported right-mapping-space postcomposition on the
opposite side. -/
theorem geometricLeftPrecomp_comp_leftMappingSpaceOpIso_hom
    (X' X Y : CochainComplex C ℤ) (f : X' ⟶ X) :
    geometricLeftPrecomp X' X Y f ≫ (leftMappingSpaceOpIso X' Y).hom =
      (leftMappingSpaceOpIso X Y).hom ≫
        SSet.opFunctor.map
          (SSet.rightMappingSpace.postcomp
            ((dgNerveEquiv R (CochainComplex C ℤ)ᵒᵖ).symm (op Y))
            (geometricLeftPrecompEdge X' X f)) := by
  simp [geometricLeftPrecomp, Category.assoc]

end dgNerve

end TauCeti
