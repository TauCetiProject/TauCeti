/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.AbelianVariety
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FieldPoints.Naturality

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

open CategoryTheory AlgebraicGeometry MonoidalCategory MonObj TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.AbelianVariety

universe u

namespace WeierstrassCurve

variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

/-- `Spec K` over itself, as the unit of the monoidal structure. -/
private def specSelfIso (K : Type u) [Field K] :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K K))) ≅ 𝟙_ (Over (Spec (.of K))) :=
  Over.isoMk (Iso.refl _) (by simp)

/-- The case `L = K` of `toAbelianVarietyPointsEquiv`. -/
private def selfPointsEquiv [DecidableEq K] :
    W.toAffine.Point ≃+ W.toAbelianVariety.Points K :=
  AddEquiv.mk'
    ((Multiplicative.ofAdd.trans W.projModelPointsMulEquiv.symm.toEquiv).trans
      (((specSelfIso K).symm.homCongr (eqToIso W.toAbelianVariety_toOver.symm)).trans
        Additive.ofMul))
    fun P Q ↦ Additive.toMul.injective <| by
      simp [MonObj.comp_mul, MonObj.mul_comp]

private theorem toMul_selfPointsEquiv_left [DecidableEq K] (P : W.toAffine.Point) :
    (W.selfPointsEquiv P).toMul.left =
      (W.projModelPointsEquiv.symm P).val ≫ eqToHom W.toAbelianVariety_toScheme.symm := by
  -- by definition of `selfPointsEquiv`
  have h : (W.selfPointsEquiv P).toMul = (specSelfIso K).hom ≫
      W.projModelPointsMulEquiv.symm (.ofAdd P) ≫ eqToHom W.toAbelianVariety_toOver.symm := rfl
  rw [h, Over.comp_left, Over.comp_left, projModelPointsMulEquiv_symm_apply_left,
    Over.eqToHom_left]
  exact Category.id_comp _

/-- The base change isomorphism, followed by the projection to `W.toAbelianVariety`, is the base
change morphism of projective models. -/
private theorem toOverHom_toAbelianVarietyBaseChangeIso_hom_left_comp_baseChangeπ (L : Type u)
    [Field L] [Algebra K L] :
    (Hom.toOverHom (W.toAbelianVarietyBaseChangeIso L).hom).left ≫
        W.toAbelianVariety.baseChangeπ L =
      eqToHom (W.map (algebraMap K L)).toAbelianVariety_toScheme ≫
        W.projModelBaseChange (algebraMap K L) ≫ eqToHom W.toAbelianVariety_toScheme.symm := by
  rw [← isoToOver_hom, isoToOver_toAbelianVarietyBaseChangeIso, baseChangeπ_def]
  simp only [Iso.trans_hom, Over.comp_left, eqToIso.hom, Over.eqToHom_left, Functor.mapIso_hom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Over.pullback_map_left]
  simp

section Extension

variable (L : Type u) [Field L] [Algebra K L] [DecidableEq L]

/-- The construction of `toAbelianVarietyPointsEquiv`, on the curve `W.map (algebraMap K L)`. -/
private def mapPointsEquiv :
    (W.map (algebraMap K L)).toAffine.Point ≃+ W.toAbelianVariety.Points L :=
  ((W.map (algebraMap K L)).selfPointsEquiv.trans
    (AddMonoidHom.toAddEquiv (Points.mapHom L (W.toAbelianVarietyBaseChangeIso L).hom)
      (Points.mapHom L (W.toAbelianVarietyBaseChangeIso L).inv)
      (by rw [← Points.mapHom_comp, Iso.hom_inv_id, Points.mapHom_id])
      (by rw [← Points.mapHom_comp, Iso.inv_hom_id, Points.mapHom_id]))).trans
    (Points.baseChangeEquiv W.toAbelianVariety L L)

variable {L} in
private theorem toMul_mapPointsEquiv_left (P : (W.map (algebraMap K L)).toAffine.Point) :
    (W.mapPointsEquiv L P).toMul.left =
      ((W.map (algebraMap K L)).projModelPointsEquiv.symm P).val ≫
        W.projModelBaseChange (algebraMap K L) ≫ eqToHom W.toAbelianVariety_toScheme.symm := by
  refine (Points.toMul_baseChangeEquiv_left (A := W.toAbelianVariety) (L := L) (M := L)
    (Points.mapHom L (W.toAbelianVarietyBaseChangeIso L).hom
      ((W.map (algebraMap K L)).selfPointsEquiv P))).trans ?_
  rw [Points.toMul_mapHom, Over.comp_left, toMul_selfPointsEquiv_left, Category.assoc,
    Category.assoc, toOverHom_toAbelianVarietyBaseChangeIso_hom_left_comp_baseChangeπ,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- **The points of an elliptic curve over an extension `L` of `K` are the points of its abelian
variety**: the point with coordinates `P` corresponds to the morphism `Spec L ⟶ projModel W` with
these homogeneous coordinates. -/
def toAbelianVarietyPointsEquiv : (W⁄L).toAffine.Point ≃+ W.toAbelianVariety.Points L :=
  W.mapPointsEquiv L

variable {L}

/-- On schemes, `toAbelianVarietyPointsEquiv` sends a point `P` of `W⁄L` to the section of the
projective model of `W⁄L` with the coordinates of `P`, projected to the projective model of `W`. -/
theorem toMul_toAbelianVarietyPointsEquiv_left (P : (W⁄L).toAffine.Point) :
    (W.toAbelianVarietyPointsEquiv L P).toMul.left =
      ((W⁄L).projModelPointsEquiv.symm P).val ≫ W.projModelBaseChange (algebraMap K L) ≫
        eqToHom W.toAbelianVariety_toScheme.symm :=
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
  refine (W.projModelPointsEquiv_symm_map_projModelHomOfAlgHom_assoc σ P _).symm.trans ?_
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (W.projModelHomOfAlgHom_projModelBaseChange σ)))

end Extension

end WeierstrassCurve
