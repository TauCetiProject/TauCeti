/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.RepresentableQuotient
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Reductive.Category
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Conjugation
import TauCeti.Algebra.AlgebraicGroup.GeometricallyReduced.FaithfullyFlat
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Reduced

/-!
# The represented center quotient of the general linear group

Over every field, `PGLₙ` is canonically the represented quotient of `GLₙ` by its scheme-theoretic
center. The comparison commutes with the conjugation homomorphism `GLₙ → PGLₙ`. This is the
analogue for `GLₙ` of `TauCeti.ProjectiveGeneralLinear.specialLinearCenterQuotientIso`; the center
of `GLₙ` is not finite, so `GLₙ → PGLₙ` is not an isogeny, and the comparison comes from the
faithful flatness of `GLₙ → PGLₙ` instead.

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.generalLinearCenterQuotientIso`: the isomorphism of `PGLₙ` with
  the represented quotient of `GLₙ` by its center.

## Main results

* `TauCeti.ProjectiveGeneralLinear.faithfullyFlat_conjugationMap`: `GLₙ → PGLₙ` is faithfully flat.
* `TauCeti.ProjectiveGeneralLinear.generalLinearCenterQuotientIso_hom_comp`: the isomorphism
  commutes with the projections from `GLₙ`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 5.49.
-/

public section

open CategoryTheory

namespace TauCeti.ProjectiveGeneralLinear

universe u

variable (n : ℕ) (k : Type u) [Field k]

/-- **`GLₙ → PGLₙ` is faithfully flat** over every field. -/
theorem faithfullyFlat_conjugationMap :
    (conjugationMap n k).hom.toAlgHom.toRingHom.FaithfullyFlat :=
  (CommHopfAlgCat.faithfullyFlat_iff_injective_of_isGeometricallyReduced _).2
    (conjugationMap_injective n k)

/-- **`PGLₙ` is the quotient of `GLₙ` by its center**: the coordinate algebra of `PGLₙ` is
canonically that of the represented center quotient of `GLₙ`. -/
noncomputable def generalLinearCenterQuotientIso :
    coordinateHopfAlgebra n k ≅
      (GeneralLinear.reductiveCoordinateHopfAlgebra k n).obj.centerQuotient.obj :=
  have := FiniteTypeCommHopfAlgCat.isIso_liftCenterQuotient_of_faithfullyFlat
    (H := (GeneralLinear.reductiveCoordinateHopfAlgebra k n).obj)
    (conjugationMap n k) (faithfullyFlat_conjugationMap n k) (kernelHopfIdeal_conjugationMap n k)
  asIso (FiniteTypeCommHopfAlgCat.liftCenterQuotient
    (H := (GeneralLinear.reductiveCoordinateHopfAlgebra k n).obj) (conjugationMap n k)
    (kernelHopfIdeal_conjugationMap n k).le)

/-- The comparison with the center quotient recovers the conjugation homomorphism
`GLₙ → PGLₙ`. -/
@[reassoc (attr := simp)]
theorem generalLinearCenterQuotientIso_hom_comp :
    (generalLinearCenterQuotientIso n k).hom ≫
        (GeneralLinear.reductiveCoordinateHopfAlgebra k n).obj.centerQuotientι =
      conjugationMap n k :=
  FiniteTypeCommHopfAlgCat.liftCenterQuotient_comp_centerQuotientι _ _

/-- The inverse comparison also commutes with the projections from `GLₙ`. -/
@[reassoc (attr := simp)]
theorem generalLinearCenterQuotientIso_inv_comp :
    (generalLinearCenterQuotientIso n k).inv ≫ conjugationMap n k =
      (GeneralLinear.reductiveCoordinateHopfAlgebra k n).obj.centerQuotientι :=
  (generalLinearCenterQuotientIso n k).inv_comp_eq.mpr
    (generalLinearCenterQuotientIso_hom_comp n k).symm

end TauCeti.ProjectiveGeneralLinear
