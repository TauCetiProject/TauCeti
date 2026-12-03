/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.AlgebraicGeometry.Curves.Genus.ConstantExtension
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Integral
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PicZero
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.GenusOne
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv

/-!
# Picard decomposition of an elliptic Weierstrass curve

The correspondence between places and codimension-one points of `projModel W` gives
`WeierstrassCurve.projModelDegreeOnePoint`. Under this correspondence, the genus-one
bijection `SchemeWeilDivisor.degreeOneEquivPicZero` agrees with
`WeierstrassCurve.pointAddEquivPicZero`. The divisor-class degree splitting at the point
at infinity gives `WeierstrassCurve.projModelPicardAddEquiv`, with coordinates `(1, P)`
for the line bundle of a point `P`.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.WeilDivisor

universe u

noncomputable section

attribute [local instance high] Scheme.functionFieldBaseAlgebra

namespace WeierstrassCurve

variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

/-- The projective model of an elliptic Weierstrass curve has genus one. -/
theorem genus_projModel : W.projModel.genus K = 1 := by
  have h := genus_eq_of_ringEquiv (RingEquiv.refl K)
    W.projModelFunctionFieldEquiv W.projModelFunctionFieldEquiv_algebraMap
  exact (W.projModel.genus_eq_genus_functionField_of_smooth.trans h.symm).trans
    W.toAffine.genus_functionField

/-- A Weierstrass point as a codimension-one point of residue degree one on the projective
model, using the place at the given point (the place at infinity for the origin). -/
def projModelDegreeOnePoint (W : WeierstrassCurve K) [W.IsElliptic] (P : W.toAffine.Point) :
    {x : CodimensionOnePoint W.projModel //
      (W.projModel ↘ Spec (.of K)).residueDegree x = 1} :=
  match P with
  | .zero => ⟨W.projModelZeroPoint, W.residueDegree_projModelZeroPoint⟩
  | .some x y h =>
    ⟨(W.projModelCodimensionOnePointEquivPlace).symm
      (Place.ofPrime K W.toAffine.FunctionField (Affine.CoordinateRing.pointPlace h.left)), by
        rw [← W.degree_projModelCodimensionOnePointEquivPlace, Equiv.apply_symm_apply,
          Place.degree_ofPrime, Affine.CoordinateRing.pointPlace.finrank_residueField_eq_one]⟩

/-- The point at infinity corresponds to `projModelZeroPoint`. -/
@[simp]
theorem coe_projModelDegreeOnePoint_zero :
    (W.projModelDegreeOnePoint .zero).val = W.projModelZeroPoint := by
  rw [projModelDegreeOnePoint]

/-- An affine point corresponds to the codimension-one point of its affine place. -/
@[simp]
theorem coe_projModelDegreeOnePoint_some {x y : K} (h : W.toAffine.Nonsingular x y) :
    (W.projModelDegreeOnePoint (.some x y h)).val =
      W.projModelCodimensionOnePointEquivPlace.symm
        (Place.ofPrime K W.toAffine.FunctionField (Affine.CoordinateRing.pointPlace h.left)) := by
  rw [projModelDegreeOnePoint]

open scoped Classical in
/-- The Weierstrass point equivalence agrees with the scheme Abel–Jacobi bijection: both
assign to a point the class of its divisor minus the origin divisor. -/
@[simp]
theorem Affine.Point.degreeOneEquivPicZero_projModelDegreeOnePoint (P : W.toAffine.Point) :
    SchemeWeilDivisor.degreeOneEquivPicZero K W.residueDegree_projModelZeroPoint
      (isIntegrallyClosedIn_functionField_of_geometricallyIntegral)
      W.genus_projModel (W.projModelDegreeOnePoint P) = W.pointAddEquivPicZero P := by
  cases P with
  | zero =>
    have hO : W.projModelDegreeOnePoint .zero =
        ⟨W.projModelZeroPoint, W.residueDegree_projModelZeroPoint⟩ :=
      Subtype.ext W.coe_projModelDegreeOnePoint_zero
    rw [hO, SchemeWeilDivisor.degreeOneEquivPicZero_base]
    exact W.pointAddEquivPicZero.map_zero.symm
  | some x y h =>
    apply Subtype.ext
    rw [SchemeWeilDivisor.coe_degreeOneEquivPicZero_apply, W.coe_pointAddEquivPicZero_some h]
    have hO := W.projModelCodimensionOnePointEquivPlace.symm_apply_eq.mpr
      (W.projModelCodimensionOnePointEquivPlace_projModelZeroPoint).symm
    rw [W.coe_projModelDegreeOnePoint_some, pointDifference_eq_ofPoint_sub, hO]

open scoped Classical in
/-- The Picard group of the projective model splits as `ℤ × W.toAffine.Point`, with degree first
and degree-zero component taken relative to the origin at infinity. -/
def projModelPicardAddEquiv : Additive (LineBundleClass W.projModel) ≃+ ℤ × W.toAffine.Point :=
  (SchemeWeilDivisor.lineBundleClassAddEquivPicZeroProdInt K
    W.residueDegree_projModelZeroPoint).trans <|
    (W.pointAddEquivPicZero.symm.prodCongr (AddEquiv.refl ℤ)).trans AddEquiv.prodComm

/-- The first coordinate of `projModelPicardAddEquiv` is the degree of the line bundle. -/
@[simp]
theorem fst_projModelPicardAddEquiv_apply (c : LineBundleClass W.projModel) :
    (W.projModelPicardAddEquiv (Additive.ofMul c)).1 = LineBundleClass.eulerDegree K c := by
  exact SchemeWeilDivisor.snd_lineBundleClassAddEquivPicZeroProdInt_apply
    K W.residueDegree_projModelZeroPoint c

open scoped Classical in
/-- The second coordinate is the point corresponding to the degree-zero part of the class,
taken relative to the origin at infinity. -/
@[simp]
theorem snd_projModelPicardAddEquiv_apply (c : LineBundleClass W.projModel) :
    (W.projModelPicardAddEquiv (Additive.ofMul c)).2 =
      W.pointAddEquivPicZero.symm ((SchemeWeilDivisor.lineBundleClassAddEquivPicZeroProdInt K
        W.residueDegree_projModelZeroPoint (Additive.ofMul c)).1) := by
  rfl

open scoped Classical in
/-- The line bundle of a Weierstrass point `P` has coordinates `(1, P)` in the degree
splitting at the origin. -/
@[simp]
theorem projModelPicardAddEquiv_toLineBundleClass_ofPoint (P : W.toAffine.Point) :
    W.projModelPicardAddEquiv (Additive.ofMul (SchemeWeilDivisor.toLineBundleClass Fact.out
      (ofPoint (W.projModelDegreeOnePoint P).val))) = (1, P) := by
  have hx := (W.projModelDegreeOnePoint P).property
  have hAJ : SchemeWeilDivisor.abelJacobiPicZero K W.residueDegree_projModelZeroPoint
      (W.projModelDegreeOnePoint P).val = W.pointAddEquivPicZero P := by
    rw [← P.degreeOneEquivPicZero_projModelDegreeOnePoint]
    apply Subtype.ext
    rw [SchemeWeilDivisor.coe_abelJacobiPicZero_of_residueDegree_eq_one K _ hx,
      SchemeWeilDivisor.coe_degreeOneEquivPicZero_apply]
  apply Prod.ext
  · rw [W.fst_projModelPicardAddEquiv_apply,
      ← SchemeWeilDivisor.snd_lineBundleClassAddEquivPicZeroProdInt_apply
        K W.residueDegree_projModelZeroPoint,
      SchemeWeilDivisor.lineBundleClassAddEquivPicZeroProdInt_toLineBundleClass_ofPoint K _ hx]
  · rw [W.snd_projModelPicardAddEquiv_apply,
      SchemeWeilDivisor.lineBundleClassAddEquivPicZeroProdInt_toLineBundleClass_ofPoint K _ hx]
    exact (congrArg W.pointAddEquivPicZero.symm hAJ).trans
      (W.pointAddEquivPicZero.symm_apply_apply P)

open scoped Classical in
/-- The inverse of `projModelPicardAddEquiv` sends `(1, P)` to the line bundle of `P`. -/
@[simp]
theorem projModelPicardAddEquiv_symm_apply_one (P : W.toAffine.Point) :
    W.projModelPicardAddEquiv.symm (1, P) =
      Additive.ofMul (SchemeWeilDivisor.toLineBundleClass Fact.out
        (ofPoint (W.projModelDegreeOnePoint P).val)) :=
  W.projModelPicardAddEquiv.symm_apply_eq.mpr
    (W.projModelPicardAddEquiv_toLineBundleClass_ofPoint P).symm

end WeierstrassCurve
