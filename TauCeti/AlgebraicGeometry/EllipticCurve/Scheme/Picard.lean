/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ConstantExtension
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Integral
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PicZero
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.GenusOne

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

open scoped Classical in
/-- The Weierstrass point equivalence agrees with the scheme Abel–Jacobi bijection: both
assign to a point the class of its divisor minus the origin divisor. -/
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
    rw [W.coe_projModelDegreeOnePoint_some, pointDifference, hO]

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
  exact SchemeWeilDivisor.snd_lineBundleClassAddEquivPicZeroProdInt_apply K
    W.residueDegree_projModelZeroPoint c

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
  have hAJ := P.degreeOneEquivPicZero_projModelDegreeOnePoint
  rw [SchemeWeilDivisor.degreeOneEquivPicZero_apply] at hAJ
  apply Prod.ext
  · rw [W.fst_projModelPicardAddEquiv_apply,
      ← SchemeWeilDivisor.snd_lineBundleClassAddEquivPicZeroProdInt_apply
        K W.residueDegree_projModelZeroPoint,
      SchemeWeilDivisor.lineBundleClassAddEquivPicZeroProdInt_toLineBundleClass_ofPoint, hx,
       Nat.cast_one]
  · rw [W.snd_projModelPicardAddEquiv_apply,
      SchemeWeilDivisor.lineBundleClassAddEquivPicZeroProdInt_toLineBundleClass_ofPoint]
    exact (congrArg W.pointAddEquivPicZero.symm hAJ).trans
      (W.pointAddEquivPicZero.symm_apply_apply P)

open scoped Classical in
/-- The inverse Picard splitting adds the specified multiple of the origin line bundle to
the degree-zero class corresponding to the point. -/
@[simp]
theorem projModelPicardAddEquiv_symm_apply (n : ℤ) (P : W.toAffine.Point) :
    W.projModelPicardAddEquiv.symm (n, P) =
      (W.pointAddEquivPicZero P : Additive (LineBundleClass W.projModel)) +
        n • Additive.ofMul (SchemeWeilDivisor.toLineBundleClass Fact.out
          (ofPoint W.projModelZeroPoint)) := by
  rw [← SchemeWeilDivisor.lineBundleClassAddEquivPicZeroProdInt_symm_apply K
    W.residueDegree_projModelZeroPoint (W.pointAddEquivPicZero P) n]
  rfl

end WeierstrassCurve
