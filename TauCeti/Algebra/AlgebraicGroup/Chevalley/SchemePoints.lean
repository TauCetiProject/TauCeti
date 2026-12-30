/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.SchemePoints

/-!
# Scheme-valued points of a Chevalley group scheme

Let `G` be the group scheme over `ℤ` of a Chevalley datum `D`. For a commutative ring `A`,
`ChevalleyDatum.schemePointsMulEquiv` identifies the group of morphisms `Spec A ⟶ G` over `ℤ` with
the group of matrices `D.points A`. The morphism of a point `g` is the spectrum of evaluation at `g`
(`ChevalleyDatum.evalRingHom`). Under this identification the left translation of the scheme `G` by
the section attached to an integral point `n` multiplies points by `n`.

## Main definitions

* `ChevalleyDatum.groupSchemePointMulEquiv`, `ChevalleyDatum.schemePointsMulEquiv`: morphisms from
  `Spec A` to the group scheme as homomorphisms out of the coordinate algebra, and as matrices.
* `ChevalleyDatum.integralSection`: integral points as sections over `ℤ` of the group scheme.

## Main results

* `ChevalleyDatum.schemePointsMulEquiv_mapValue`: the identification of scheme-valued points
  with matrices commutes with change of the value ring.
* `ChevalleyDatum.schemePointsMulEquiv_comp_groupSchemeι`: composing with the closed immersion of
  the group scheme into `GLₙ` is the inclusion of the matrix points into `GLₙ(A)`.
* `ChevalleyDatum.schemePointsMulEquiv_comp_leftTranslation`: translation by an integral point is
  multiplication on points.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.UniversalEnvelopingAlgebra WithConv
open scoped CategoryTheory.MonObj

namespace TauCeti.DynkinType.ChevalleyDatum

noncomputable section

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- The points of the coordinate algebra with values in `A` are the morphisms from `Spec A` to the
group scheme over `ℤ`, as groups. -/
def groupSchemePointMulEquiv (A : Type) [CommRing A] :
    WithConv (D.coordinateHopfAlgebra →ₐ[ℤ] A) ≃*
      ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ D.groupScheme.X) :=
  CommHopfAlgCat.mapMulEquivOfPresentation D.coordinateHopfAlgebra A
    (kostantToralGroupScheme_eq_hopfSpec _ _ _ _ _ _ _ _)

/-- The morphism of schemes underlying a point is the spectrum of its homomorphism. -/
theorem groupSchemePointMulEquiv_apply_left (A : Type) [CommRing A]
    (q : WithConv (D.coordinateHopfAlgebra →ₐ[ℤ] A)) :
    (D.groupSchemePointMulEquiv A q).left =
      Spec.map (CommRingCat.ofHom q.ofConv.toRingHom) ≫ eqToHom D.groupScheme_X_left.symm :=
  CommHopfAlgCat.mapMulEquivOfPresentation_apply_left D.coordinateHopfAlgebra A
    (kostantToralGroupScheme_eq_hopfSpec _ _ _ _ _ _ _ _) D.groupScheme_X_left _

/-- Changing the value ring of a point is precomposition with the map of spectra. -/
theorem specMap_comp_groupSchemePointMulEquiv {A B : Type} [CommRing A] [CommRing B]
    (f : A →ₐ[ℤ] B) (q : WithConv (D.coordinateHopfAlgebra →ₐ[ℤ] A)) :
    (Spec.map (CommRingCat.ofHom f.toRingHom)).asOver (Spec (CommRingCat.of ℤ)) ≫
        D.groupSchemePointMulEquiv A q =
      D.groupSchemePointMulEquiv B (toConv (f.comp q.ofConv)) := by
  apply (D.groupSchemePointMulEquiv B).symm.injective
  rw [MulEquiv.symm_apply_apply, groupSchemePointMulEquiv, groupSchemePointMulEquiv,
    CommHopfAlgCat.mapMulEquivOfPresentation_mapValue, MulEquiv.symm_apply_apply,
    HopfAlgebra.mapPoints_apply, CommAlgCat.hom_ofHom]

/-- **Scheme-valued points are matrix points**: the group of morphisms from `Spec A` to the group
scheme over `ℤ` is the group `D.points A` of matrices. -/
def schemePointsMulEquiv (A : Type) [CommRing A] :
    ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ D.groupScheme.X) ≃*
      D.points A :=
  (D.pointsPresentation A).schemePointsMulEquiv
    (kostantToralGroupScheme_eq_hopfSpec _ _ _ _ _ _ _ _)

/-- The matrix point of the morphism attached to a homomorphism out of the coordinate algebra is the
specialization of the universal point along the homomorphism. -/
@[simp↓]
theorem schemePointsMulEquiv_groupSchemePointMulEquiv (A : Type) [CommRing A]
    (q : WithConv (D.coordinateHopfAlgebra →ₐ[ℤ] A)) :
    D.schemePointsMulEquiv A (D.groupSchemePointMulEquiv A q) =
      (D.pointsPresentation _).map (D.pointsPresentation A) q.ofConv.toRingHom
        D.universalPoint := by
  rw [schemePointsMulEquiv, groupSchemePointMulEquiv,
    GeneralLinear.IntegralPointsPresentation.schemePointsMulEquiv_mapMulEquivOfPresentation,
    map_universalPoint, toConv_ofConv]

/-- The morphism of schemes underlying a matrix point is the spectrum of evaluation at the
point. -/
theorem schemePointsMulEquiv_symm_apply_left (A : Type) [CommRing A] (g : D.points A) :
    ((D.schemePointsMulEquiv A).symm g).left =
      Spec.map (CommRingCat.ofHom (D.evalRingHom g)) ≫ eqToHom D.groupScheme_X_left.symm := by
  rw [evalRingHom_eq_mulEquiv_symm]
  exact (D.pointsPresentation A).schemePointsMulEquiv_symm_apply_left _ D.groupScheme_X_left g

/-- **The matrix of a scheme-valued point is the matrix of its inclusion into `GLₙ`**: composing
with the closed immersion of the group scheme into `GLₙ` is the inclusion of `D.points A` into
`GLₙ(A)`. -/
@[simp]
theorem schemePointsMulEquiv_comp_groupSchemeι (A : Type) [CommRing A]
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ D.groupScheme.X) :
    GeneralLinear.schemePointsMulEquiv D.dim A (p ≫ D.groupSchemeι.hom.hom) =
      (D.schemePointsMulEquiv A p : Matrix.GeneralLinearGroup (Fin D.dim) A) := by
  obtain ⟨q, rfl⟩ := (D.groupSchemePointMulEquiv A).surjective p
  rw [schemePointsMulEquiv, groupSchemePointMulEquiv,
    GeneralLinear.IntegralPointsPresentation.schemePointsMulEquiv_mapMulEquivOfPresentation,
    GeneralLinear.IntegralPointsPresentation.coe_mulEquiv_apply, CommHopfAlgCat.quotientPointsHom,
    groupSchemeι_def]
  -- The group scheme and the coordinate algebra of `D` abbreviate those of its toral closure.
  exact schemePointsMulEquiv_mapMulEquivOfPresentation_comp_kostantToralGroupSchemeι
    _ _ _ _ _ _ _ _ A q

/-- The comparison commutes with change of the value ring. -/
theorem schemePointsMulEquiv_mapValue {A B : Type} [CommRing A] [CommRing B] (f : A →ₐ[ℤ] B)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ D.groupScheme.X) :
    D.schemePointsMulEquiv B
        ((Spec.map (CommRingCat.ofHom f.toRingHom)).asOver (Spec (CommRingCat.of ℤ)) ≫ p) =
      (D.pointsPresentation A).map (D.pointsPresentation B) f.toRingHom
        (D.schemePointsMulEquiv A p) :=
  (D.pointsPresentation A).schemePointsMulEquiv_mapValue _ (D.pointsPresentation B) f p

/-- The integral points of `D` are the sections `Spec ℤ ⟶ G` of the group scheme, as groups: the
section given by an integral point corresponds to the `ℤ`-valued point of the scheme `G`. -/
def integralSection :
    D.points ℤ ≃* (𝟙_ (Over (Spec (CommRingCat.of ℤ))) ⟶ D.groupScheme.X) :=
  (D.pointsPresentation ℤ).integralSection (kostantToralGroupScheme_eq_hopfSpec _ _ _ _ _ _ _ _)

/-- The integral point of a section is the matrix of its restriction to `Spec ℤ`. -/
theorem integralSection_symm_apply (x : 𝟙_ (Over (Spec (CommRingCat.of ℤ))) ⟶ D.groupScheme.X) :
    D.integralSection.symm x = D.schemePointsMulEquiv ℤ (toUnit _ ≫ x) :=
  (D.pointsPresentation ℤ).integralSection_symm_apply _ x

/-- The section given by an integral point `n`, restricted to `Spec A`, is the image of `n` in the
`A`-valued points. -/
@[simp↓]
theorem toUnit_comp_integralSection (A : Type) [CommRing A] (n : D.points ℤ) :
    toUnit ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ))) ≫ D.integralSection n =
      (D.schemePointsMulEquiv A).symm
        ((D.pointsPresentation ℤ).map (D.pointsPresentation A) (Int.castRingHom A) n) :=
  (D.pointsPresentation ℤ).toUnit_comp_integralSection _ (D.pointsPresentation A) n

/-- The underlying morphism of the section given by an integral point is the spectrum of evaluation
at the point. -/
@[simp↓]
theorem integralSection_left (n : D.points ℤ) :
    (D.integralSection n).left =
      Spec.map (CommRingCat.ofHom (D.evalRingHom n)) ≫ eqToHom D.groupScheme_X_left.symm := by
  rw [evalRingHom_eq_mulEquiv_symm]
  exact (D.pointsPresentation ℤ).integralSection_left _ D.groupScheme_X_left n

/-- **Left translation of the group scheme by an integral point `n` is multiplication by `n` on
points** with values in every commutative ring. -/
theorem schemePointsMulEquiv_comp_leftTranslation (A : Type) [CommRing A] (n : D.points ℤ)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ D.groupScheme.X) :
    D.schemePointsMulEquiv A (p ≫ (leftTranslation (D.integralSection n)).hom) =
      (D.pointsPresentation ℤ).map (D.pointsPresentation A) (Int.castRingHom A) n *
        D.schemePointsMulEquiv A p :=
  (D.pointsPresentation ℤ).schemePointsMulEquiv_comp_leftTranslation _ (D.pointsPresentation A) n p

end

end TauCeti.DynkinType.ChevalleyDatum
