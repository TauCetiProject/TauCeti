/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
import Mathlib.AlgebraicGeometry.Limits
import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Sections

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
* `ChevalleyDatum.integralSection`: the section over `ℤ` given by an integral point.

## Main results

* `ChevalleyDatum.schemePointsMulEquiv_specMap_comp`: the identification of scheme-valued points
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
  (D.groupSchemePointMulEquiv A).symm.trans
    ((D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A))

/-- The matrix point of the morphism attached to a homomorphism out of the coordinate algebra is the
specialization of the universal point along the homomorphism. -/
theorem schemePointsMulEquiv_groupSchemePointMulEquiv (A : Type) [CommRing A]
    (q : WithConv (D.coordinateHopfAlgebra →ₐ[ℤ] A)) :
    D.schemePointsMulEquiv A (D.groupSchemePointMulEquiv A q) =
      (D.pointsPresentation _).map (D.pointsPresentation A) q.ofConv.toRingHom
        D.universalPoint := by
  rw [schemePointsMulEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, map_universalPoint,
    toConv_ofConv]

/-- The morphism of schemes underlying a matrix point is the spectrum of evaluation at the
point. -/
theorem schemePointsMulEquiv_symm_apply_left (A : Type) [CommRing A] (g : D.points A) :
    ((D.schemePointsMulEquiv A).symm g).left =
      Spec.map (CommRingCat.ofHom (D.evalRingHom g)) ≫ eqToHom D.groupScheme_X_left.symm := by
  rw [schemePointsMulEquiv, MulEquiv.symm_trans_apply, MulEquiv.symm_symm,
    groupSchemePointMulEquiv_apply_left, evalRingHom_eq_mulEquiv_symm]

/-- **The matrix of a scheme-valued point is the matrix of its inclusion into `GLₙ`**: composing
with the closed immersion of the group scheme into `GLₙ` is the inclusion of `D.points A` into
`GLₙ(A)`. -/
@[simp]
theorem schemePointsMulEquiv_comp_groupSchemeι (A : Type) [CommRing A]
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ D.groupScheme.X) :
    GeneralLinear.schemePointsMulEquiv D.dim A (p ≫ D.groupSchemeι.hom.hom) =
      (D.schemePointsMulEquiv A p : Matrix.GeneralLinearGroup (Fin D.dim) A) := by
  obtain ⟨q, rfl⟩ := (D.groupSchemePointMulEquiv A).surjective p
  rw [schemePointsMulEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    GeneralLinear.IntegralPointsPresentation.coe_mulEquiv_apply, CommHopfAlgCat.quotientPointsHom,
    groupSchemeι_def, groupSchemePointMulEquiv]
  -- The group scheme and the coordinate algebra of `D` abbreviate those of its toral closure.
  exact schemePointsMulEquiv_mapMulEquivOfPresentation_comp_kostantToralGroupSchemeι
    _ _ _ _ _ _ _ _ A q

/-- The comparison commutes with change of the value ring. -/
theorem schemePointsMulEquiv_specMap_comp {A B : Type} [CommRing A] [CommRing B] (f : A →ₐ[ℤ] B)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ D.groupScheme.X) :
    D.schemePointsMulEquiv B
        ((Spec.map (CommRingCat.ofHom f.toRingHom)).asOver (Spec (CommRingCat.of ℤ)) ≫ p) =
      (D.pointsPresentation A).map (D.pointsPresentation B) f.toRingHom
        (D.schemePointsMulEquiv A p) := by
  rw [schemePointsMulEquiv, schemePointsMulEquiv, groupSchemePointMulEquiv,
    groupSchemePointMulEquiv]
  refine CommHopfAlgCat.mapMulEquivOfPresentation_symm_trans_mapValue D.coordinateHopfAlgebra f _
    _ _ _ (fun q => ?_) p
  have h := (D.pointsPresentation A).mulEquiv_mapPoints (D.pointsPresentation B)
    (CommAlgCat.ofHom f) q
  rwa [HopfAlgebra.mapPoints_apply, CommAlgCat.hom_ofHom, ← AlgHom.mapValue_apply,
    ← AlgHom.toRingHom_eq_coe] at h

/-- The section `Spec ℤ ⟶ G` of the group scheme given by an integral point: the section
corresponding to the `ℤ`-valued point of the scheme `G`. -/
def integralSection (n : D.points ℤ) :
    𝟙_ (Over (Spec (CommRingCat.of ℤ))) ⟶ D.groupScheme.X :=
  (specSectionsMulEquiv ℤ D.groupScheme.X).symm ((D.schemePointsMulEquiv ℤ).symm n)

/-- The section given by an integral point `n`, restricted to `Spec A`, is the image of `n` in the
`A`-valued points. -/
theorem toUnit_comp_integralSection (A : Type) [CommRing A] (n : D.points ℤ) :
    toUnit ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ))) ≫ D.integralSection n =
      (D.schemePointsMulEquiv A).symm
        ((D.pointsPresentation ℤ).map (D.pointsPresentation A) (Int.castRingHom A) n) := by
  rw [MulEquiv.eq_symm_apply, integralSection, ← comp_toUnit_assoc
      ((Spec.map (CommRingCat.ofHom (Algebra.ofId ℤ A).toRingHom)).asOver (Spec (.of ℤ))),
    toUnit_comp_specSectionsMulEquiv_symm, schemePointsMulEquiv_specMap_comp,
    MulEquiv.apply_symm_apply, RingHom.ext_int (Int.castRingHom A) (Algebra.ofId ℤ A).toRingHom]

/-- The underlying morphism of the section given by an integral point is the spectrum of evaluation
at the point. -/
@[simp]
theorem integralSection_left (n : D.points ℤ) :
    (D.integralSection n).left =
      Spec.map (CommRingCat.ofHom (D.evalRingHom n)) ≫ eqToHom D.groupScheme_X_left.symm := by
  rw [← schemePointsMulEquiv_symm_apply_left, ← toUnit_comp_specSectionsMulEquiv_symm ℤ _
    ((D.schemePointsMulEquiv ℤ).symm n), ← integralSection, Over.comp_left, Over.toUnit_left,
    specZIsTerminal.hom_ext (Over.hom _) (𝟙 _)]
  -- `rw` cannot cancel the identity: the underlying scheme of the monoidal unit over `Spec ℤ` is
  -- `Spec ℤ` only after unfolding.
  exact (Category.id_comp _).symm

/-- The section given by a product of integral points is the product of the sections. -/
@[simp]
theorem integralSection_mul (m n : D.points ℤ) :
    D.integralSection (m * n) = D.integralSection m * D.integralSection n := by
  simp only [integralSection, map_mul]

/-- The section given by the identity is the identity section. -/
@[simp]
theorem integralSection_one : D.integralSection 1 = 1 := by
  simp only [integralSection, map_one]

/-- The section given by the inverse of an integral point is the inverse of the section. -/
@[simp]
theorem integralSection_inv (n : D.points ℤ) :
    D.integralSection n⁻¹ = (D.integralSection n)⁻¹ := by
  simp only [integralSection, map_inv]

/-- **Left translation of the group scheme by an integral point `n` is multiplication by `n` on
points** with values in every commutative ring. -/
theorem schemePointsMulEquiv_comp_leftTranslation (A : Type) [CommRing A] (n : D.points ℤ)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ D.groupScheme.X) :
    D.schemePointsMulEquiv A (p ≫ (leftTranslation (D.integralSection n)).hom) =
      (D.pointsPresentation ℤ).map (D.pointsPresentation A) (Int.castRingHom A) n *
        D.schemePointsMulEquiv A p := by
  rw [comp_leftTranslation_hom, map_mul, toUnit_comp_integralSection, MulEquiv.apply_symm_apply]

end

end TauCeti.DynkinType.ChevalleyDatum
