/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ConstantExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PicZero
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.AbelJacobi.DegreeSplitting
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

-- Use the geometric integrality of `projModelOver` for the inherited structure morphism.
local instance {K : Type u} [Field K] (W : WeierstrassCurve K) :
    GeometricallyIntegral (W.projModel ↘ Spec (.of K)) :=
  W.geometricallyIntegral_over_projModel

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
  | .zero => ⟨W.projModelZeroPoint, by
    rw [over_projModel, coe_projModelZeroPoint]
    exact residueDegree_eq_one_of_section
      W.projModelZero_projModelOver (IsLocalRing.closedPoint K)⟩
  | .some x y h =>
    ⟨(W.projModelCodimensionOnePointEquivPlace).symm
      (Place.ofPrime K W.toAffine.FunctionField (Affine.CoordinateRing.pointPlace h.left)), by
        rw [← W.degree_projModelCodimensionOnePointEquivPlace, Equiv.apply_symm_apply,
          Place.degree_ofPrime, Affine.CoordinateRing.pointPlace.finrank_residueField_eq_one]⟩

/-- The point at infinity corresponds to `projModelZeroPoint`. -/
@[simp]
theorem projModelDegreeOnePoint_zero (W : WeierstrassCurve K) [W.IsElliptic] :
    W.projModelDegreeOnePoint .zero =
      ⟨W.projModelZeroPoint, by
        rw [over_projModel, coe_projModelZeroPoint]
        exact residueDegree_eq_one_of_section
          W.projModelZero_projModelOver (IsLocalRing.closedPoint K)⟩ := by
  rw [projModelDegreeOnePoint]

open scoped Classical in
/-- The Weierstrass point equivalence agrees with the scheme Abel–Jacobi bijection: both
assign to a point the class of its divisor minus the origin divisor. -/
@[simp]
theorem Affine.Point.degreeOneEquivPicZero_projModelDegreeOnePoint (P : W.toAffine.Point) :
    SchemeWeilDivisor.degreeOneEquivPicZero K (x₀ := W.projModelZeroPoint)
      (by
        rw [over_projModel, coe_projModelZeroPoint]
        exact residueDegree_eq_one_of_section
          W.projModelZero_projModelOver (IsLocalRing.closedPoint K))
      (isIntegrallyClosedIn_functionField_of_geometricallyIntegral)
      W.genus_projModel (W.projModelDegreeOnePoint P) = W.pointAddEquivPicZero P := by
  cases P with
  | zero =>
    rw [W.projModelDegreeOnePoint_zero, SchemeWeilDivisor.degreeOneEquivPicZero_base]
    exact W.pointAddEquivPicZero.map_zero.symm
  | some x y h =>
    apply Subtype.ext
    rw [SchemeWeilDivisor.coe_degreeOneEquivPicZero_apply, W.coe_pointAddEquivPicZero_some h]
    have hO := W.projModelCodimensionOnePointEquivPlace.symm_apply_eq.mpr
      (W.projModelCodimensionOnePointEquivPlace_projModelZeroPoint).symm
    simp only [hO, WeierstrassCurve.projModelDegreeOnePoint, pointDifference]

open scoped Classical in
/-- The Picard group of the projective model splits as `ℤ × W.toAffine.Point`, with degree first
and degree-zero component taken relative to the origin at infinity. -/
def projModelPicardAddEquiv : Additive (LineBundleClass W.projModel) ≃+ ℤ × W.toAffine.Point :=
  (SchemeWeilDivisor.classGroupAddEquivLineBundleClass W.projModel).symm.trans <|
    (AlgebraicGeometry.WeilDivisor.OrderSystem.classGroupAddEquivPicZeroProdInt
      (AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme W.projModel)
      (fun x ↦ ((W.projModel ↘ Spec (.of K)).residueDegree x : ℤ))
      (SchemeWeilDivisor.isWeightedDegreeZero_residueDegree K Fact.out)
      (x₀ := W.projModelZeroPoint)
      (by
        rw [over_projModel, coe_projModelZeroPoint]
        exact_mod_cast residueDegree_eq_one_of_section
          W.projModelZero_projModelOver (IsLocalRing.closedPoint K))).trans <|
      (((SchemeWeilDivisor.classGroupPicZeroAddEquivPicZero K W.projModel).trans
        W.pointAddEquivPicZero.symm).prodCongr (AddEquiv.refl ℤ)).trans AddEquiv.prodComm

open scoped Classical in
/-- On a divisor class, `projModelPicardAddEquiv` computes the degree splitting in the
scheme order system and transports the degree-zero factor to the Weierstrass points. -/
@[simp]
theorem projModelPicardAddEquiv_classGroupToLineBundleClass
    (d : (OrderSystem.ofScheme W.projModel).ClassGroup) :
    W.projModelPicardAddEquiv (Additive.ofMul
      (SchemeWeilDivisor.classGroupToLineBundleClass Fact.out d)) =
      (Prod.map
        (W.pointAddEquivPicZero.symm ∘
          SchemeWeilDivisor.classGroupPicZeroAddEquivPicZero K W.projModel) id
        ((OrderSystem.ofScheme W.projModel).classGroupAddEquivPicZeroProdInt
          (fun x ↦ ((W.projModel ↘ Spec (.of K)).residueDegree x : ℤ))
          (SchemeWeilDivisor.isWeightedDegreeZero_residueDegree K Fact.out)
          (x₀ := W.projModelZeroPoint)
          (by
            rw [over_projModel, coe_projModelZeroPoint]
            exact_mod_cast residueDegree_eq_one_of_section
              W.projModelZero_projModelOver (IsLocalRing.closedPoint K)) d)).swap := by
  rw [← SchemeWeilDivisor.classGroupAddEquivLineBundleClass_apply,
    projModelPicardAddEquiv, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  rfl

/-- The first coordinate of `projModelPicardAddEquiv` is the degree of the line bundle. -/
@[simp]
theorem fst_projModelPicardAddEquiv_apply (c : LineBundleClass W.projModel) :
    (W.projModelPicardAddEquiv (Additive.ofMul c)).1 = LineBundleClass.eulerDegree K c := by
  obtain ⟨d, rfl⟩ := SchemeWeilDivisor.classGroupToLineBundleClass_surjective Fact.out c
  rw [W.projModelPicardAddEquiv_classGroupToLineBundleClass,
    SchemeWeilDivisor.eulerDegree_classGroupToLineBundleClass,
    OrderSystem.classGroupAddEquivPicZeroProdInt_apply]
  rfl

open scoped Classical in
/-- The line bundle of a Weierstrass point `P` has coordinates `(1, P)` in the degree
splitting at the origin. -/
@[simp]
theorem projModelPicardAddEquiv_toLineBundleClass_ofPoint (W : WeierstrassCurve K)
    [W.IsElliptic] (P : W.toAffine.Point) :
    W.projModelPicardAddEquiv (Additive.ofMul (SchemeWeilDivisor.toLineBundleClass Fact.out
      (AlgebraicGeometry.WeilDivisor.ofPoint (W.projModelDegreeOnePoint P).val))) = (1, P) := by
  let x := W.projModelDegreeOnePoint P
  let d := (AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme W.projModel).divisorClass
    (AlgebraicGeometry.WeilDivisor.ofPoint x.val)
  have hc : SchemeWeilDivisor.classGroupToLineBundleClass Fact.out d =
      SchemeWeilDivisor.toLineBundleClass Fact.out
        (AlgebraicGeometry.WeilDivisor.ofPoint x.val) :=
    SchemeWeilDivisor.classGroupToLineBundleClass_divisorClass _ _
  rw [← hc, W.projModelPicardAddEquiv_classGroupToLineBundleClass,
    OrderSystem.classGroupAddEquivPicZeroProdInt_divisorClass_ofPoint]
  have hx : ((W.projModel ↘ Spec (.of K)).residueDegree x.val : ℤ) = 1 := by
    exact_mod_cast x.property
  refine Prod.ext hx ?_
  apply W.pointAddEquivPicZero.injective
  dsimp only [Prod.map, Prod.swap, Function.comp_apply, Prod.snd]
  rw [AddEquiv.apply_symm_apply, ← P.degreeOneEquivPicZero_projModelDegreeOnePoint]
  apply Subtype.ext
  -- Convert the weighted correction to the same difference used by the scheme bijection.
  rw [SchemeWeilDivisor.coe_classGroupPicZeroAddEquivPicZero_apply,
    OrderSystem.coe_weightedAbelJacobiClass,
    weightedPointBaseDifference_eq_pointDifference_of_weight_eq_one
      (w := fun y : CodimensionOnePoint W.projModel ↦
        ((W.projModel ↘ Spec (.of K)).residueDegree y : ℤ))
      (x₀ := W.projModelZeroPoint) (x := x.val) hx]
  rw [SchemeWeilDivisor.classGroupAddEquivLineBundleClass_apply,
    SchemeWeilDivisor.classGroupToLineBundleClass_divisorClass,
    SchemeWeilDivisor.coe_degreeOneEquivPicZero_apply]

end WeierstrassCurve
