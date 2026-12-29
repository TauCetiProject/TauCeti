/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.RepresentableQuotient
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.CentralIsogeny
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Center.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.CentralIsogeny.Isomorphism

/-!
# The represented center quotient of the special linear group

Over every field, `PGLₙ` is canonically the represented quotient of `SLₙ` by its full
scheme-theoretic center. The comparison commutes with the conjugation homomorphism
`SLₙ → PGLₙ`, and is therefore a comparison of quotient maps, rather than just an
abstract isomorphism of groups. This includes characteristics dividing `n`, where the
center can be nonreduced.

The construction applies `centerQuotientIsoOfIsCentralIsogeny` to the central isogeny
proved in `SpecialLinear.CentralIsogeny` and the centerless target from
`ProjectiveGeneralLinear.Center.Basic`. Specializing the faithfully-flat quotient universal property
(`CommHopfAlgCat.existsUnique_comp_iff_kernelHopfIdeal_le_of_faithfullyFlat`) shows that an
affine-group morphism out of `SLₙ` factors uniquely through `SLₙ ⟶ PGLₙ` iff its scheme-theoretic
kernel contains `Z(SLₙ)` (`existsUnique_comp_conjugationMap_iff`).

The homomorphism `SLₙ → PGLₙ` commutes with base change along every morphism of commutative rings
(`SpecialLinear.baseChangeMap_conjugationMap_comp`). So the projection of `SLₙ` to its center
quotient becomes `SLₙ → PGLₙ` after scalar extension
(`baseChangeMap_specialLinearCenterQuotientIso_hom_comp_centerQuotientι`).

## References

* J. S. Milne, *Algebraic Groups* (2017), §21, the adjoint quotient of `SLₙ`.
-/

public section

open CategoryTheory

namespace TauCeti.ProjectiveGeneralLinear

universe u v

/-- **The homomorphism `SLₙ → PGLₙ` commutes with base change.** -/
@[reassoc]
theorem _root_.TauCeti.SpecialLinear.baseChangeMap_conjugationMap_comp (n : ℕ) (R : Type u)
    [CommRing R] (K : Type (max u v)) [CommRing K] [Algebra R K] :
    CommHopfAlgCat.baseChangeMap (K := K) (SpecialLinear.conjugationMap n R) ≫
        (SpecialLinear.coordinateHopfAlgebraBaseChangeIso R K n).hom =
      (coordinateHopfAlgebraBaseChangeIso n R K).hom ≫ SpecialLinear.conjugationMap n K := by
  rw [SpecialLinear.conjugationMap_def, SpecialLinear.conjugationMap_def,
    ← baseChangeMap_conjugationMap_comp_assoc,
    ← SpecialLinear.baseChangeMap_coordinateMap_comp_coordinateHopfAlgebraBaseChangeIso_hom]
  rw [← CommHopfAlgCat.baseChangeFunctor_map, ← CommHopfAlgCat.baseChangeFunctor_map,
    ← CommHopfAlgCat.baseChangeFunctor_map, Functor.map_comp, Category.assoc]

variable (n : ℕ) (k : Type u) [Field k]

/-- The projective general linear coordinate algebra is canonically the coordinate algebra
of the represented center quotient of `SLₙ`. -/
noncomputable def specialLinearCenterQuotientIso :
    coordinateHopfAlgebra n k ≅
      (SpecialLinear.finiteTypeCoordinateHopfAlgebra k n).centerQuotient.obj := by
  let e := eqToIso (SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj k n).symm
  exact FiniteTypeCommHopfAlgCat.centerQuotientIsoOfIsCentralIsogeny
    (SpecialLinear.conjugationMap n k ≫ e.hom)
    (by
      rw [CommHopfAlgCat.isCentralIsogeny_iff_isCentralIsogeny_hopfSpec_map]
      simpa only [op_comp, Functor.map_comp] using
        ((GroupScheme.centralIsogenies k).cancel_left_of_respectsIso
          ((AlgebraicGeometry.hopfSpec (CommRingCat.of k)).map e.hom.op)
          ((AlgebraicGeometry.hopfSpec (CommRingCat.of k)).map
            (SpecialLinear.conjugationMap n k).op)).mpr
          ((CommHopfAlgCat.isCentralIsogeny_iff_isCentralIsogeny_hopfSpec_map _).mp
            (SpecialLinear.isCentralIsogeny_conjugationMap n k)))
    (centerDefiningIdeal_eq_augmentation n k)

/-- The comparison with the center quotient recovers the standard conjugation homomorphism
`SLₙ → PGLₙ`. -/
@[reassoc (attr := simp)]
theorem specialLinearCenterQuotientIso_hom_comp :
    (specialLinearCenterQuotientIso n k).hom ≫
        (SpecialLinear.finiteTypeCoordinateHopfAlgebra k n).centerQuotientι ≫
        eqToHom (SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj k n) =
      SpecialLinear.conjugationMap n k := by
  simp [specialLinearCenterQuotientIso]

/-- The comparison with the center quotient identifies the projection of `SLₙ` with the standard
conjugation homomorphism `SLₙ → PGLₙ`. -/
@[reassoc]
theorem specialLinearCenterQuotientIso_hom_comp_centerQuotientι :
    (specialLinearCenterQuotientIso n k).hom ≫
        (SpecialLinear.finiteTypeCoordinateHopfAlgebra k n).centerQuotientι =
      SpecialLinear.conjugationMap n k ≫
        eqToHom (SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj k n).symm := by
  simp only [← specialLinearCenterQuotientIso_hom_comp, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

/-- The inverse comparison also intertwines the standard quotient projections. -/
@[reassoc (attr := simp)]
theorem specialLinearCenterQuotientIso_inv_comp :
    (specialLinearCenterQuotientIso n k).inv ≫ SpecialLinear.conjugationMap n k =
      (SpecialLinear.finiteTypeCoordinateHopfAlgebra k n).centerQuotientι ≫
        eqToHom (SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj k n) :=
  (specialLinearCenterQuotientIso n k).inv_comp_eq.mpr
    (specialLinearCenterQuotientIso_hom_comp n k).symm

/-- The projection of `SLₙ` to its center quotient, extended to a commutative `k`-algebra
`K`, is the conjugation homomorphism `SLₙ → PGLₙ` over `K`. -/
theorem baseChangeMap_specialLinearCenterQuotientIso_hom_comp_centerQuotientι
    (K : Type (max u v)) [CommRing K] [Algebra k K] :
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

/-- Over any field and in every rank `n`, an affine-group morphism out of `SLₙ` factors (uniquely)
through `SLₙ ⟶ PGLₙ` (`SpecialLinear.conjugationMap n k`) iff its kernel contains `Z(SLₙ)`. -/
theorem existsUnique_comp_conjugationMap_iff {n : ℕ} {k : Type u} [Field k]
    {K : _root_.CommHopfAlgCat.{u} k} (g : K ⟶ SpecialLinear.coordinateHopfAlgebra k n) :
    (∃! ψ : K ⟶ coordinateHopfAlgebra n k, ψ ≫ SpecialLinear.conjugationMap n k = g) ↔
      CommHopfAlgCat.kernelHopfIdeal g ≤
        CommHopfAlgCat.centerDefiningIdeal (SpecialLinear.coordinateHopfAlgebra k n) := by
  rw [← SpecialLinear.kernelHopfIdeal_conjugationMap (n := n) (k := k)]
  exact CommHopfAlgCat.existsUnique_comp_iff_kernelHopfIdeal_le_of_faithfullyFlat
    (SpecialLinear.conjugationMap n k) g
    (SpecialLinear.isCentralIsogeny_conjugationMap n k).faithfullyFlat

end TauCeti.ProjectiveGeneralLinear
