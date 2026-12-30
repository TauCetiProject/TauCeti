/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ConstantExtension
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PicZero
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.GenusOne

/-!
# Picard decomposition of an elliptic Weierstrass curve

The correspondence between places and codimension-one points of `projModel W` gives
`WeierstrassCurve.projModelDegreeOnePoint`. The Abel–Jacobi class of the corresponding point
agrees with `WeierstrassCurve.pointAddEquivPicZero`, as does the genus-one bijection
`SchemeWeilDivisor.degreeOneEquivPicZero` evaluated at that point. Since the section of a point
passes through that codimension-one point (`WeierstrassCurve.coe_projModelPointsEquiv_symm_apply`),
the Abel–Jacobi class of the point of a section is the class of its point of `W`. The
divisor-class degree splitting at the point at infinity gives
`WeierstrassCurve.projModelPicardAddEquiv`, with coordinates `(1, P)` for the line bundle of a
point `P`.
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
/-- The scheme Abel–Jacobi class of a Weierstrass point is its image under
`pointAddEquivPicZero`: both subtract the divisor of the origin. -/
@[simp]
theorem Affine.Point.abelJacobiPicZero_projModelDegreeOnePoint (P : W.toAffine.Point) :
    SchemeWeilDivisor.abelJacobiPicZero K W.residueDegree_projModelZeroPoint
      (W.projModelDegreeOnePoint P).val = W.pointAddEquivPicZero P := by
  cases P with
  | zero =>
    rw [W.coe_projModelDegreeOnePoint_zero, SchemeWeilDivisor.abelJacobiPicZero_base]
    exact W.pointAddEquivPicZero.map_zero.symm
  | some x y h =>
    apply Subtype.ext
    rw [SchemeWeilDivisor.coe_abelJacobiPicZero_of_residueDegree_eq_one K
      W.residueDegree_projModelZeroPoint (W.projModelDegreeOnePoint (.some x y h)).property,
      W.coe_pointAddEquivPicZero_some h]
    have hO := W.projModelCodimensionOnePointEquivPlace.symm_apply_eq.mpr
      (W.projModelCodimensionOnePointEquivPlace_projModelZeroPoint).symm
    rw [W.coe_projModelDegreeOnePoint_some, pointDifference, hO]

open scoped Classical in
/-- **The Abel–Jacobi class of a rational point is the class of its Weierstrass point.** If a
codimension-one point `y` of the projective model lies on a section `s` of the structure morphism,
the class of `(y) - (O)` is `pointAddEquivPicZero` of the point of `W` corresponding to `s`. -/
theorem abelJacobiPicZero_eq_pointAddEquivPicZero_projModelPointsEquiv
    (s : {g : Spec (.of K) ⟶ W.projModel // g ≫ W.projModelOver = 𝟙 _})
    {y : CodimensionOnePoint W.projModel} {t : Spec (.of K)} (hy : (y : W.projModel) = s.val t) :
    SchemeWeilDivisor.abelJacobiPicZero K W.residueDegree_projModelZeroPoint y =
      W.pointAddEquivPicZero (W.projModelPointsEquiv s) := by
  have hy' : y = (W.projModelDegreeOnePoint (W.projModelPointsEquiv s)).val := Subtype.ext <| by
    rw [hy, ← W.coe_projModelPointsEquiv_symm_apply _ t, Equiv.symm_apply_apply]
  rw [hy', Affine.Point.abelJacobiPicZero_projModelDegreeOnePoint]

open scoped Classical in
/-- On an elliptic Weierstrass curve, `SchemeWeilDivisor.degreeOneEquivPicZero` based at the
point at infinity agrees with `pointAddEquivPicZero` via `projModelDegreeOnePoint`. -/
theorem Affine.Point.degreeOneEquivPicZero_projModelDegreeOnePoint (P : W.toAffine.Point) :
    SchemeWeilDivisor.degreeOneEquivPicZero K W.residueDegree_projModelZeroPoint W.genus_projModel
      (W.projModelDegreeOnePoint P) = W.pointAddEquivPicZero P := by
  rw [SchemeWeilDivisor.degreeOneEquivPicZero_apply, P.abelJacobiPicZero_projModelDegreeOnePoint]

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
  rw [projModelPicardAddEquiv]
  simp only [AddEquiv.trans_apply, AddEquiv.prodCongr_apply,
    AddEquiv.coe_prodComm, Prod.swap, AddEquiv.refl_apply,
    SchemeWeilDivisor.snd_lineBundleClassAddEquivPicZeroProdInt_apply]

open scoped Classical in
/-- The second coordinate is the point corresponding to the degree-zero part of the class,
taken relative to the origin at infinity. -/
@[simp]
theorem snd_projModelPicardAddEquiv_apply (c : LineBundleClass W.projModel) :
    (W.projModelPicardAddEquiv (Additive.ofMul c)).2 =
      W.pointAddEquivPicZero.symm ((SchemeWeilDivisor.lineBundleClassAddEquivPicZeroProdInt K
        W.residueDegree_projModelZeroPoint (Additive.ofMul c)).1) := by
  rw [projModelPicardAddEquiv]
  simp only [AddEquiv.trans_apply, AddEquiv.prodCongr_apply,
    AddEquiv.coe_prodComm, Prod.swap]

open scoped Classical in
/-- The line bundle of a Weierstrass point `P` has coordinates `(1, P)` in the degree
splitting at the origin. -/
@[simp]
theorem Affine.Point.projModelPicardAddEquiv_toLineBundleClass_ofPoint (P : W.toAffine.Point) :
    W.projModelPicardAddEquiv (Additive.ofMul (SchemeWeilDivisor.toLineBundleClass Fact.out
      (ofPoint (W.projModelDegreeOnePoint P).val))) = (1, P) := by
  have hx := (W.projModelDegreeOnePoint P).property
  apply Prod.ext
  · rw [W.fst_projModelPicardAddEquiv_apply,
      ← SchemeWeilDivisor.snd_lineBundleClassAddEquivPicZeroProdInt_apply
        K W.residueDegree_projModelZeroPoint,
      SchemeWeilDivisor.lineBundleClassAddEquivPicZeroProdInt_toLineBundleClass_ofPoint, hx,
       Nat.cast_one]
  · simp only [W.snd_projModelPicardAddEquiv_apply,
      SchemeWeilDivisor.lineBundleClassAddEquivPicZeroProdInt_toLineBundleClass_ofPoint,
      P.abelJacobiPicZero_projModelDegreeOnePoint, AddEquiv.symm_apply_apply]

open scoped Classical in
/-- The inverse Picard splitting adds the specified multiple of the origin line bundle to
the degree-zero class corresponding to the point. -/
@[simp]
theorem projModelPicardAddEquiv_symm_apply (n : ℤ) (P : W.toAffine.Point) :
    W.projModelPicardAddEquiv.symm (n, P) =
      (W.pointAddEquivPicZero P : Additive (LineBundleClass W.projModel)) +
        n • Additive.ofMul (SchemeWeilDivisor.toLineBundleClass Fact.out
          (ofPoint W.projModelZeroPoint)) := by
  rw [projModelPicardAddEquiv]
  simp only [AddEquiv.symm_trans_apply, AddEquiv.coe_prodComm_symm,
    Prod.swap, AddEquiv.prodCongr_symm, AddEquiv.prodCongr_apply, AddEquiv.symm_symm,
    AddEquiv.refl_symm, AddEquiv.refl_apply,
    SchemeWeilDivisor.lineBundleClassAddEquivPicZeroProdInt_symm_apply]

open scoped Classical in
/-- The class with coordinates `(n, P)` is that of `𝒪(P) ⊗ 𝒪(O)^(n - 1)`: the Picard group is
generated by the line bundles of points. -/
theorem projModelPicardAddEquiv_symm_eq_ofPoint_add (n : ℤ) (P : W.toAffine.Point) :
    W.projModelPicardAddEquiv.symm (n, P) =
      Additive.ofMul (SchemeWeilDivisor.toLineBundleClass Fact.out
          (ofPoint (W.projModelDegreeOnePoint P).val)) +
        (n - 1) • Additive.ofMul (SchemeWeilDivisor.toLineBundleClass Fact.out
          (ofPoint (W.projModelDegreeOnePoint 0).val)) := by
  rw [AddEquiv.symm_apply_eq, map_add, map_zsmul,
    Affine.Point.projModelPicardAddEquiv_toLineBundleClass_ofPoint,
    Affine.Point.projModelPicardAddEquiv_toLineBundleClass_ofPoint]
  simp

/-- The class of `𝒪(P - O)` has coordinates `(0, P)`. -/
@[simp]
theorem projModelPicardAddEquiv_pointAddEquivPicZero [h : DecidableEq K] (P : W.toAffine.Point) :
    W.projModelPicardAddEquiv (W.pointAddEquivPicZero P : Additive (LineBundleClass W.projModel)) =
      (0, P) := by
  obtain rfl : h = fun _ _ ↦ Classical.propDecidable _ := Subsingleton.elim _ _
  classical
  rw [← AddEquiv.eq_symm_apply, projModelPicardAddEquiv_symm_apply, zero_smul, add_zero]

end WeierstrassCurve
