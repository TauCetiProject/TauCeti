/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGNerve.LeftMappingSpace.Basic
public import TauCeti.AlgebraicTopology.DGNerve.Quasicategory
public import TauCeti.AlgebraicTopology.Quasicategory.Postcomposition

/-!
# Geometric precomposition on dg-nerve left mapping spaces

A closed degree-zero morphism `f : X' ⟶ X` determines a map from the left mapping space out of `X`
to the one out of `X'`. We construct it geometrically using `SSet.rightMappingSpace.postcomp`:
pass to the opposite dg nerve, postcompose in its right mapping space, and transport back through
`leftMappingSpaceOpIso`. This geometric map provides one side of the comparison with Hom-complex
precomposition under the Dold–Kan isomorphism.
-/

public section

open CategoryTheory Opposite Simplicial

namespace TauCeti

universe v u

open DGNerve

namespace dgNerve

variable {R : Type v} [CommRing R]
variable {D : Type u} [DGCategory R D]

/-- Geometric precomposition on left mapping spaces, obtained from right-mapping-space
postcomposition in the opposite dg nerve. -/
noncomputable def geometricLeftPrecomp
    (X' X Y : D) (f : dgCycles R X' X) :
    ((dgNerve R D).leftMappingSpace
      ((dgNerveEquiv R D).symm X) ((dgNerveEquiv R D).symm Y) : SSet) ⟶
    ((dgNerve R D).leftMappingSpace
      ((dgNerveEquiv R D).symm X') ((dgNerveEquiv R D).symm Y) : SSet) :=
  (leftMappingSpaceOpIso X Y).symm.homCongr (leftMappingSpaceOpIso X' Y).symm
    (SSet.opFunctor.map
      (SSet.rightMappingSpace.postcomp
        ((dgNerveEquiv R Dᵒᵖ).symm (op Y)) (edgeMk R Dᵒᵖ (opDGCycle f))))

/-- The geometric map is precisely transported right-mapping-space postcomposition on the
opposite side. -/
@[reassoc (attr := simp)]
theorem geometricLeftPrecomp_comp_leftMappingSpaceOpIso_hom
    (X' X Y : D) (f : dgCycles R X' X) :
    geometricLeftPrecomp X' X Y f ≫ (leftMappingSpaceOpIso X' Y).hom =
      (leftMappingSpaceOpIso X Y).hom ≫
        SSet.opFunctor.map
          (SSet.rightMappingSpace.postcomp
            ((dgNerveEquiv R Dᵒᵖ).symm (op Y)) (edgeMk R Dᵒᵖ (opDGCycle f))) := by
  simp [geometricLeftPrecomp, Category.assoc]

end dgNerve

end TauCeti
