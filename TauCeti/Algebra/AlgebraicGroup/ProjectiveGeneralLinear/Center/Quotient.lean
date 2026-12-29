/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.RepresentableQuotient
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.SpecialLinear
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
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
* `TauCeti.ProjectiveGeneralLinear.specialLinearGeneralLinearCenterQuotientIso`: the resulting
  isomorphism between the center quotients of `SLₙ` and `GLₙ`.

## Main results

* `TauCeti.ProjectiveGeneralLinear.faithfullyFlat_conjugationMap`: `GLₙ → PGLₙ` is faithfully flat.
* `TauCeti.ProjectiveGeneralLinear.generalLinearCenterQuotientIso_hom_comp`: the isomorphism
  commutes with the projections from `GLₙ`.
* `TauCeti.ProjectiveGeneralLinear.specialLinearGeneralLinearCenterQuotientIso_hom_comp`: the
  isomorphism between the center quotients of `SLₙ` and `GLₙ` is induced by `SLₙ → GLₙ`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 5.49.
-/

public section

open CategoryTheory

namespace TauCeti.ProjectiveGeneralLinear

universe u v

variable (n : ℕ) (k : Type u) [Field k]

/-- **`GLₙ → PGLₙ` is faithfully flat** over every field. -/
theorem faithfullyFlat_conjugationMap :
    (conjugationMap n k).hom.toAlgHom.toRingHom.FaithfullyFlat :=
  (CommHopfAlgCat.Hom.faithfullyFlat_iff_injective _).2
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

/-- The groups `SLₙ` and `GLₙ` have the same center quotient `PGLₙ`. -/
noncomputable def specialLinearGeneralLinearCenterQuotientIso :
    (SpecialLinear.finiteTypeCoordinateHopfAlgebra k n).centerQuotient.obj ≅
      (GeneralLinear.reductiveCoordinateHopfAlgebra k n).obj.centerQuotient.obj :=
  (specialLinearCenterQuotientIso n k).symm ≪≫ generalLinearCenterQuotientIso n k

/-- The isomorphism between the center quotients of `SLₙ` and `GLₙ` is compatible with their
identifications with `PGLₙ`. -/
@[reassoc (attr := simp)]
theorem specialLinearCenterQuotientIso_hom_comp_specialLinearGeneralLinearCenterQuotientIso_hom :
    (specialLinearCenterQuotientIso n k).hom ≫
        (specialLinearGeneralLinearCenterQuotientIso n k).hom =
      (generalLinearCenterQuotientIso n k).hom :=
  (specialLinearCenterQuotientIso n k).hom_inv_id_assoc _

/-- The inverse isomorphism between the center quotients is also compatible with their
identifications with `PGLₙ`. -/
@[reassoc (attr := simp)]
theorem generalLinearCenterQuotientIso_hom_comp_specialLinearGeneralLinearCenterQuotientIso_inv :
    (generalLinearCenterQuotientIso n k).hom ≫
        (specialLinearGeneralLinearCenterQuotientIso n k).inv =
      (specialLinearCenterQuotientIso n k).hom :=
  (generalLinearCenterQuotientIso n k).hom_inv_id_assoc _

/-- The isomorphism between the center quotients of `SLₙ` and `GLₙ` is induced by the inclusion
`SLₙ → GLₙ`: it commutes with the projections. -/
@[reassoc (attr := simp)]
theorem specialLinearGeneralLinearCenterQuotientIso_hom_comp :
    (specialLinearGeneralLinearCenterQuotientIso n k).hom ≫
        (GeneralLinear.reductiveCoordinateHopfAlgebra k n).obj.centerQuotientι ≫
          SpecialLinear.coordinateMap k n =
      (SpecialLinear.finiteTypeCoordinateHopfAlgebra k n).centerQuotientι ≫
        eqToHom (SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj k n) := by
  rw [← specialLinearCenterQuotientIso_inv_comp, Iso.eq_inv_comp,
    specialLinearCenterQuotientIso_hom_comp_specialLinearGeneralLinearCenterQuotientIso_hom_assoc]
  -- The group of the bundled reductive `GLₙ` is the source of `SpecialLinear.coordinateMap` only
  -- after unfolding, so the last two equations are composed as terms.
  exact (generalLinearCenterQuotientIso_hom_comp_assoc n k _).trans
    (SpecialLinear.conjugationMap_def n k).symm

/-- The inverse isomorphism between the center quotients of `SLₙ` and `GLₙ` also commutes with the
projections and the inclusion `SLₙ → GLₙ`. -/
@[reassoc (attr := simp)]
theorem specialLinearGeneralLinearCenterQuotientIso_inv_comp :
    (specialLinearGeneralLinearCenterQuotientIso n k).inv ≫
        (SpecialLinear.finiteTypeCoordinateHopfAlgebra k n).centerQuotientι ≫
          eqToHom (SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj k n) =
      (GeneralLinear.reductiveCoordinateHopfAlgebra k n).obj.centerQuotientι ≫
        SpecialLinear.coordinateMap k n :=
  (Iso.inv_comp_eq _).mpr (specialLinearGeneralLinearCenterQuotientIso_hom_comp n k).symm

/-- The projection of `SLₙ` to its center quotient, extended to a field `K` over `k`, is the
conjugation homomorphism `SLₙ → PGLₙ` over `K`. -/
theorem baseChangeMap_specialLinearCenterQuotientIso_hom_comp_centerQuotientι
    (K : Type (max u v)) [Field K] [Algebra k K] :
    (coordinateHopfAlgebraBaseChangeIso n k K).inv ≫
        CommHopfAlgCat.baseChangeMap (K := K) (specialLinearCenterQuotientIso n k).hom ≫
          CommHopfAlgCat.baseChangeMap
            (SpecialLinear.finiteTypeCoordinateHopfAlgebra k n).centerQuotientι =
      SpecialLinear.conjugationMap n K ≫
        (SpecialLinear.coordinateHopfAlgebraBaseChangeIso k K n).inv ≫
          CommHopfAlgCat.baseChangeMap
            (eqToHom (SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj k n).symm) := by
  have hconj := SpecialLinear.baseChangeMap_conjugationMap_comp n k K
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at hconj
  rw [← reassoc_of% hconj, ← (CommHopfAlgCat.baseChangeFunctor (K := K)).map_comp,
    ← (CommHopfAlgCat.baseChangeFunctor (K := K)).map_comp,
    specialLinearCenterQuotientIso_hom_comp_centerQuotientι]

end TauCeti.ProjectiveGeneralLinear
