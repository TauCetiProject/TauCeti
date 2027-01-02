/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Closed
public import TauCeti.CategoryTheory.Monoidal.Closed.ProjectionFormula

/-!
# Projection formula for restriction to a slice

For a small site and a sheaf of commutative rings, let `F` denote restriction of
module sheaves to the slice over `X`. Given `a : L ⊣ F`, the isomorphism
`CategoryTheory.Sheaf.overProjectionIso` identifies `L (A ⊗ F B)` with `L A ⊗ B`.
It specializes `CategoryTheory.Adjunction.projectionIsoRight`.

To compute the unit followed by the image of the projection map, use
`(a.homEquiv_unit _ _ _).symm.trans (a.homEquiv_projectionIsoRight_hom_app A B)`.
Given also `b : F ⊣ G`, the mate
`ihomLeftAdjointObjEquiv b a A (R.overProjectionIso X a A)` compares internal Homs.
Its evaluation formula is `ihomLeftAdjointObjEquiv_hom_app_comp_counit`.

## References

* P. Scholze, *Étale cohomology of diamonds* (2017), proof of Proposition 23.3.
-/

public section

open CategoryTheory MonoidalCategory

universe u

noncomputable section

namespace CategoryTheory.Sheaf

open SheafOfModules
open TauCeti.SheafOfModules (ringCatSheaf monoidalCategory monoidalClosed symmetricCategory)

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u}) (X : C)

/-- The tensor product of module sheaves over the restricted ring sheaf. -/
local instance overProjectionMonoidalCategory : MonoidalCategory
    (SheafOfModules.{u} ((ringCatSheaf R).over X)) :=
  monoidalCategory (R.over X)

/-- The symmetry of the tensor product of module sheaves on the slice. -/
local instance overProjectionSymmetricCategory : SymmetricCategory
    (SheafOfModules.{u} ((ringCatSheaf R).over X)) :=
  symmetricCategory (R.over X)

/-- The closed structure for the tensor product of module sheaves on the slice. -/
local instance overProjectionMonoidalClosed : MonoidalClosed
    (SheafOfModules.{u} ((ringCatSheaf R).over X)) :=
  monoidalClosed (R.over X)

/-- Restriction to the slice preserves internal Hom. -/
local instance overProjectionIhomComparison (M : SheafOfModules.{u} (ringCatSheaf R)) :
    IsIso ((overFunctor (ringCatSheaf R) X).ihomComparison M) := by
  rw [← overIhomComparison_def]
  exact isIso_overIhomComparison R X M

variable {L : SheafOfModules.{u} ((ringCatSheaf R).over X) ⥤
    SheafOfModules.{u} (ringCatSheaf R)}
  (a : L ⊣ overFunctor (ringCatSheaf R) X) (A : SheafOfModules.{u} ((ringCatSheaf R).over X))

-- The abbreviation lets importing files apply the generic component and mate lemmas
-- directly to the slice comparison, with the same local instances.
/-- The projection formula for a left adjoint to restriction, with the restricted factor
on the right. -/
abbrev overProjectionIso :
    overFunctor (ringCatSheaf R) X ⋙ tensorLeft A ⋙ L ≅ tensorLeft (L.obj A) :=
  a.projectionIsoRight A

end CategoryTheory.Sheaf

end
