/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.SchemePoints
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.ToralExtension.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.SchemePoints

/-!
# Scheme-valued points of the group scheme of a toral extension

Let `G` be the group scheme over `ℤ` of a toral extension `E` of a Chevalley datum. For a
commutative ring `A`, `ToralExtension.schemePointsMulEquiv` identifies the group of morphisms
`Spec A ⟶ G` over `ℤ` with the group of matrices `E.points A`. Under this identification the left
translation of the scheme `G` by the section attached to an integral point `n` multiplies points by
`n`.

These are the constructions of
`TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.SchemePoints` for the defining ideal
of `G` in the coordinate ring of `GLₙ`.

## Main definitions

* `ToralExtension.schemePointsMulEquiv`: morphisms from `Spec A` to the group scheme, as matrices.
* `ToralExtension.integralSection`: integral points as sections over `ℤ` of the group scheme.

## Main results

* `ToralExtension.schemePointsMulEquiv_comp_groupSchemeι`: composing with the closed immersion of
  the group scheme into `GLₙ` is the inclusion of the matrix points into `GLₙ(A)`.
* `ToralExtension.schemePointsMulEquiv_comp_groupSchemeInclusion` and
  `ToralExtension.schemePointsMulEquiv_comp_torus`: on points, the closed immersions of the group
  scheme of `D` and of the larger torus are the inclusions of the matrix points.
* `ToralExtension.schemePointsMulEquiv_mapValue`: the identification of scheme-valued points with
  matrices commutes with change of the value ring.
* `ToralExtension.schemePointsMulEquiv_comp_leftTranslation`: translation by an integral point is
  multiplication on points.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.UniversalEnvelopingAlgebra WithConv
open scoped CategoryTheory.MonObj

namespace TauCeti.DynkinType.ChevalleyDatum.ToralExtension

noncomputable section

variable {t : DynkinType} {ht : t.Valid} {D : ChevalleyDatum t ht} {κ : Type} [Finite κ]
variable (E : D.ToralExtension κ)

/-- **Scheme-valued points are matrix points**: the group of morphisms from `Spec A` to the group
scheme of a toral extension over `ℤ` is the group `E.points A` of matrices. -/
def schemePointsMulEquiv (A : Type) [CommRing A] :
    ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ E.groupScheme.X) ≃* E.points A :=
  (E.pointsPresentation A).schemePointsMulEquiv
    (kostantToralGroupScheme_eq_hopfSpec _ _ _ _ _ _ _ _)

/-- The morphism of schemes underlying a matrix point is the spectrum of the homomorphism out of the
coordinate algebra that corresponds to the point. -/
theorem schemePointsMulEquiv_symm_apply_left (A : Type) [CommRing A] (g : E.points A) :
    ((E.schemePointsMulEquiv A).symm g).left =
      Spec.map (CommRingCat.ofHom
        (((E.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)).symm g).ofConv.toRingHom) ≫
          eqToHom E.groupScheme_X_left.symm :=
  (E.pointsPresentation A).schemePointsMulEquiv_symm_apply_left _ E.groupScheme_X_left g

/-- **The matrix of a scheme-valued point is the matrix of its inclusion into `GLₙ`**: composing
with the closed immersion of the group scheme into `GLₙ` is the inclusion of `E.points A` into
`GLₙ(A)`. -/
@[simp]
theorem schemePointsMulEquiv_comp_groupSchemeι (A : Type) [CommRing A]
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ E.groupScheme.X) :
    GeneralLinear.schemePointsMulEquiv D.dim A (p ≫ E.groupSchemeι.hom.hom) =
      (E.schemePointsMulEquiv A p : Matrix.GeneralLinearGroup (Fin D.dim) A) :=
  (E.pointsPresentation A).schemePointsMulEquiv_comp_quotientSpecι _
    (by rw [groupSchemeι_def, kostantToralGroupSchemeι_def, eqToHom_refl, Category.id_comp]) p

/-- On points, the inclusion of the group scheme of `D` is the inclusion of its matrix points. -/
@[simp↓]
theorem schemePointsMulEquiv_comp_groupSchemeInclusion (A : Type) [CommRing A]
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ D.groupScheme.X) :
    E.schemePointsMulEquiv A (p ≫ E.groupSchemeInclusion.hom.hom) =
      E.pointsInclusion A (D.schemePointsMulEquiv A p) := by
  refine Subtype.ext ?_
  rw [← schemePointsMulEquiv_comp_groupSchemeι, coe_pointsInclusion,
    ← D.schemePointsMulEquiv_comp_groupSchemeι, ← E.groupSchemeInclusion_comp_groupSchemeι,
    Grp.comp_hom_hom, Category.assoc]

/-- On points, the larger torus is `ToralExtension.torusPoints`. -/
@[simp↓]
theorem schemePointsMulEquiv_comp_torus {κ : Type} [Fintype κ] (E : D.ToralExtension κ) (A : Type)
    [CommRing A]
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶
      (SplitTorus.groupScheme ℤ κ).X) :
    E.schemePointsMulEquiv A (p ≫ E.torus.hom.hom) =
      E.torusPoints A (SplitTorus.schemePointsMulEquiv p) := by
  refine Subtype.ext ?_
  rw [← schemePointsMulEquiv_comp_groupSchemeι, coe_torusPoints,
    ← GeneralLinear.schemePointsMulEquiv_weightTorus, ← E.torus_comp_groupSchemeι,
    Grp.comp_hom_hom, Category.assoc]

/-- The identification of scheme-valued points with matrices commutes with change of the value
ring. -/
theorem schemePointsMulEquiv_mapValue {A B : Type} [CommRing A] [CommRing B] (f : A →ₐ[ℤ] B)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ E.groupScheme.X) :
    E.schemePointsMulEquiv B
        ((Spec.map (CommRingCat.ofHom f.toRingHom)).asOver (Spec (CommRingCat.of ℤ)) ≫ p) =
      (E.pointsPresentation A).map (E.pointsPresentation B) f.toRingHom
        (E.schemePointsMulEquiv A p) :=
  (E.pointsPresentation A).schemePointsMulEquiv_mapValue _ (E.pointsPresentation B) f p

/-- The integral points of a toral extension are the sections `Spec ℤ ⟶ G` of its group scheme, as
groups. -/
def integralSection :
    E.points ℤ ≃* (𝟙_ (Over (Spec (CommRingCat.of ℤ))) ⟶ E.groupScheme.X) :=
  (E.pointsPresentation ℤ).integralSection (kostantToralGroupScheme_eq_hopfSpec _ _ _ _ _ _ _ _)

/-- The integral point of a section is the matrix of its restriction to `Spec ℤ`. -/
theorem integralSection_symm_apply (x : 𝟙_ (Over (Spec (CommRingCat.of ℤ))) ⟶ E.groupScheme.X) :
    E.integralSection.symm x = E.schemePointsMulEquiv ℤ (toUnit _ ≫ x) :=
  (E.pointsPresentation ℤ).integralSection_symm_apply _ x

/-- The section given by an integral point `n`, restricted to `Spec A`, is the image of `n` in the
`A`-valued points. -/
@[simp↓]
theorem toUnit_comp_integralSection (A : Type) [CommRing A] (n : E.points ℤ) :
    toUnit ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ))) ≫ E.integralSection n =
      (E.schemePointsMulEquiv A).symm
        ((E.pointsPresentation ℤ).map (E.pointsPresentation A) (Int.castRingHom A) n) :=
  (E.pointsPresentation ℤ).toUnit_comp_integralSection _ (E.pointsPresentation A) n

/-- The underlying morphism of the section given by an integral point is the spectrum of the
homomorphism out of the coordinate algebra that corresponds to the point. -/
theorem integralSection_left (n : E.points ℤ) :
    (E.integralSection n).left =
      Spec.map (CommRingCat.ofHom
        (((E.pointsPresentation ℤ).mulEquiv (A := CommAlgCat.of ℤ ℤ)).symm n).ofConv.toRingHom) ≫
          eqToHom E.groupScheme_X_left.symm :=
  (E.pointsPresentation ℤ).integralSection_left _ E.groupScheme_X_left n

/-- **Left translation of the group scheme by an integral point `n` is multiplication by `n` on
points** with values in every commutative ring. -/
theorem schemePointsMulEquiv_comp_leftTranslation (A : Type) [CommRing A] (n : E.points ℤ)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ E.groupScheme.X) :
    E.schemePointsMulEquiv A (p ≫ (leftTranslation (E.integralSection n)).hom) =
      (E.pointsPresentation ℤ).map (E.pointsPresentation A) (Int.castRingHom A) n *
        E.schemePointsMulEquiv A p :=
  (E.pointsPresentation ℤ).schemePointsMulEquiv_comp_leftTranslation _ (E.pointsPresentation A) n p

end

end TauCeti.DynkinType.ChevalleyDatum.ToralExtension
