/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.AbelianVariety
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Addition.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FieldPoints.Naturality
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Points

/-!
# The points of an elliptic curve as points of an abelian variety

Let `W` be an elliptic Weierstrass curve over a field `K`, and let `L` be a field extension of `K`.
The points of `W` over `L` given by coordinates, with the group law of Mathlib, are the points over
`L` of the abelian variety `W.toAbelianVariety`, the morphisms `Spec L ⟶ projModel W` over `Spec K`.
This file gives the isomorphism of groups and shows that it is natural in `L`.

## Main definitions

* `WeierstrassCurve.toAbelianVarietyPointsEquiv`: the isomorphism
  `(W⁄L).toAffine.Point ≃+ W.toAbelianVariety.Points L`.

## Main results

* `WeierstrassCurve.toMul_toAbelianVarietyPointsEquiv_left`: on schemes, it is the point of the
  projective model of `W⁄L` with the given coordinates, projected to that of `W`.
* `WeierstrassCurve.map_toAbelianVarietyPointsEquiv`: it is natural for `K`-algebra homomorphisms
  `L →ₐ[K] M`.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, Chapter III, §3.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open scoped MonObj

universe u

namespace WeierstrassCurve

variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
  (L : Type u) [Field L] [Algebra K L] [DecidableEq L]

/-- The construction of `toAbelianVarietyPointsEquiv`, on the curve `W.map (algebraMap K L)`: its
points are the sections of its projective model, which is the base change of that of `W`.

The curve `W⁄L` is `W.map (algebraMap K L)` by definition of `WeierstrassCurve.baseChange`, but `rw`
does not see this. The lemmas on projective models are about `W.map (algebraMap K L)`, so the
construction and the computation of its underlying morphism are done for this form of the curve. -/
private def mapPointsEquiv :
    (W.map (algebraMap K L)).toAffine.Point ≃+ W.toAbelianVariety.Points L :=
  have : IsMonHom (eqToIso W.toAbelianVariety_toOver.symm).hom :=
    W.isMonHom_eqToHom_toAbelianVariety_toOver_symm
  MulEquiv.toAdditiveRight (((W.map (algebraMap K L)).projModelPointsMulEquiv.symm.trans
    (Over.sectionsMulEquivOfIsPullback (G := Over.mk W.projModelOver)
      (G' := Over.mk (W.map (algebraMap K L)).projModelOver)
      (W.isPullback_projModelBaseChange (algebraMap K L)) (by
        rw [mul_projModelOver_left, mul_projModelOver_left]
        exact W.additionMorphism_projModelBaseChange (algebraMap K L)))).trans
      (Hom.mulEquivCongrRight (eqToIso W.toAbelianVariety_toOver.symm) _))

variable {L} in
private theorem toMul_mapPointsEquiv_left (P : (W.map (algebraMap K L)).toAffine.Point) :
    (W.mapPointsEquiv L P).toMul.left =
      ((W.map (algebraMap K L)).projModelPointsEquiv.symm P).val ≫
        W.projModelBaseChange (algebraMap K L) ≫ eqToHom W.toAbelianVariety_toScheme.symm := by
  -- by definition of `mapPointsEquiv`
  have h : (W.mapPointsEquiv L P).toMul =
      Over.sectionsMulEquivOfIsPullback (G := Over.mk W.projModelOver)
        (G' := Over.mk (W.map (algebraMap K L)).projModelOver)
        (W.isPullback_projModelBaseChange (algebraMap K L)) _
        ((W.map (algebraMap K L)).projModelPointsMulEquiv.symm (.ofAdd P)) ≫
      eqToHom W.toAbelianVariety_toOver.symm := rfl
  rw [h, Over.comp_left, Over.sectionsMulEquivOfIsPullback_apply_left,
    projModelPointsMulEquiv_symm_apply_left, Over.eqToHom_left, Category.assoc, toAdd_ofAdd]

/-- **The points of an elliptic curve over an extension `L` of `K` are the points of its abelian
variety**: the point with coordinates `P` corresponds to the morphism `Spec L ⟶ projModel W` with
these homogeneous coordinates. -/
def toAbelianVarietyPointsEquiv : (W⁄L).toAffine.Point ≃+ W.toAbelianVariety.Points L :=
  -- `W⁄L` is `W.map (algebraMap K L)` by definition of `WeierstrassCurve.baseChange`
  W.mapPointsEquiv L

variable {L}

/-- On schemes, `toAbelianVarietyPointsEquiv` sends a point `P` of `W⁄L` to the section of the
projective model of `W⁄L` with the coordinates of `P`, projected to the projective model of `W`. -/
@[simp]
theorem toMul_toAbelianVarietyPointsEquiv_left (P : (W⁄L).toAffine.Point) :
    (W.toAbelianVarietyPointsEquiv L P).toMul.left =
      ((W⁄L).projModelPointsEquiv.symm P).val ≫ W.projModelBaseChange (algebraMap K L) ≫
        eqToHom W.toAbelianVariety_toScheme.symm :=
  -- `W⁄L` is `W.map (algebraMap K L)` by definition of `WeierstrassCurve.baseChange`
  W.toMul_mapPointsEquiv_left P

variable {M : Type u} [Field M] [Algebra K M] [DecidableEq M]

/-- **The identification of points is natural in the field**: a homomorphism `σ : L →ₐ[K] M` acts on
`W.toAbelianVariety.Points L` as it acts on the coordinates. For `L = M` this describes the Galois
action. -/
@[simp]
theorem map_toAbelianVarietyPointsEquiv (σ : L →ₐ[K] M) (P : (W⁄L).toAffine.Point) :
    Points.map σ (W.toAbelianVarietyPointsEquiv L P) =
      W.toAbelianVarietyPointsEquiv M (Affine.Point.map σ P) := by
  ext1
  rw [Points.toMul_map_left, toMul_toAbelianVarietyPointsEquiv_left,
    toMul_toAbelianVarietyPointsEquiv_left]
  -- the lemmas on projective models are about `W.map (algebraMap K L)` and
  -- `W.map (algebraMap K M)`, which are `W⁄L` and `W⁄M` by definition of
  -- `WeierstrassCurve.baseChange`; `rw` does not see this
  refine (W.projModelPointsEquiv_symm_map_projModelHomOfAlgHom_assoc σ P _).symm.trans ?_
  exact congrArg (_ ≫ ·) (W.projModelHomOfAlgHom_projModelBaseChange_assoc σ _)

end WeierstrassCurve
