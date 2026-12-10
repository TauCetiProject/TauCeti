/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Plane.Rational.Basic
public import TauCeti.AlgebraicGeometry.Normalization.Modification
public import TauCeti.AlgebraicGeometry.Normalization.Regular
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.FunctionField
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Polynomial.Quotient
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Finite
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.KrullDimension.Integral

/-!
# Normalization of the rational modular-polynomial plane curve

The projection to the source $j$-line is a finite free cover of rank $ψ(n)$. The rational
plane curve has dimension one, and its normalization in its function field is regular,
finite over the plane curve and an isomorphism over a dense open. At level one the equation
is the diagonal, so its normalization maps isomorphically to the plane curve.

## References

* J. S. Milne, [Modular Functions and Modular Forms](https://www.jmilne.org/math/CourseNotes/MF.pdf)
  (Theorem 6.1 and §7).
* [The Stacks Project, Lemma 33.41.1](https://stacks.math.columbia.edu/tag/0C45).
-/

public noncomputable section

open Matrix.GeneralLinearGroup

open CategoryTheory AlgebraicGeometry Polynomial UpperHalfPlane
open TauCeti.AlgebraicGeometry
open scoped MatrixGroups Polynomial.Bivariate

namespace TauCeti.ModularForm

variable (n : ℕ) [NeZero n]

instance : Module.Finite ℚ[X] (RationalModularPolynomialCoordinateRing n) :=
  ((monic_modularPolynomial n).map (mapRingHom (Int.castRingHom ℚ))).finite_adjoinRoot

instance : Module.Free ℚ[X] (RationalModularPolynomialCoordinateRing n) :=
  ((monic_modularPolynomial n).map (mapRingHom (Int.castRingHom ℚ))).free_adjoinRoot

/-- The coordinate ring is free of rank $ψ(n)$ over the source $j$-line. -/
theorem finrank_rationalModularPolynomialCoordinateRing :
    (Module.finrank ℚ[X] (RationalModularPolynomialCoordinateRing n) : ℤ) =
      ArithmeticFunction.dedekindPsi n := by
  have h : Module.finrank ℚ[X] (RationalModularPolynomialCoordinateRing n) =
      (modularPolynomial n).natDegree := by
    rw [(AdjoinRoot.powerBasis' ((monic_modularPolynomial n).map _)).finrank,
      AdjoinRoot.powerBasis'_dim, (monic_modularPolynomial n).natDegree_map]
  simp [h, natDegree_modularPolynomial, FixedDetMatrices.card_primitiveReps]

/-- Projection of the modular equation to the source $j$-line. -/
abbrev rationalModularPolynomialPlaneSource :
    rationalModularPolynomialPlane n ⟶ Spec (.of ℚ[X]) :=
  Spec.algebraMap ℚ[X] (RationalModularPolynomialCoordinateRing n)

instance : IsFinite (rationalModularPolynomialPlaneSource n) :=
  (IsFinite.SpecMap_iff _).mpr <| (RingHom.finite_algebraMap (A := ℚ[X])
    (B := RationalModularPolynomialCoordinateRing n)).mpr inferInstance

instance : Flat (rationalModularPolynomialPlaneSource n) :=
  Flat.SpecMap_iff.mpr <| (RingHom.flat_algebraMap_iff (R := ℚ[X])
    (S := RationalModularPolynomialCoordinateRing n)).mpr inferInstance

/-- The rational modular-polynomial plane curve has dimension one. -/
theorem topologicalKrullDim_rationalModularPolynomialPlane :
    topologicalKrullDim (rationalModularPolynomialPlane n) = 1 := by
  rw [rationalModularPolynomialPlane, AlgebraicGeometry.topologicalKrullDim_Spec,
    ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := ℚ[X])
    (S := RationalModularPolynomialCoordinateRing n),
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

/-- The structure map of the rational modular-polynomial plane curve. -/
abbrev rationalModularPolynomialPlaneToSpec : rationalModularPolynomialPlane n ⟶ Spec (.of ℚ) :=
  Spec.algebraMap ℚ (RationalModularPolynomialCoordinateRing n)

instance : LocallyOfFiniteType (rationalModularPolynomialPlaneToSpec n) :=
  HasRingHomProperty.Spec_iff.mpr <| (RingHom.finiteType_algebraMap (A := ℚ)
    (B := RationalModularPolynomialCoordinateRing n)).mpr
      (Algebra.FiniteType.trans (S := ℚ[X]) inferInstance inferInstance)

local notation "η" => Scheme.fromSpecStalk (rationalModularPolynomialPlane n)
  (genericPoint (rationalModularPolynomialPlane n))

/-- The normalization morphism of the rational plane modular equation is finite. -/
instance isFinite_rationalModularPolynomialPlaneNormalization : IsFinite (η).fromNormalization :=
  isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (rationalModularPolynomialPlaneToSpec n)

/-- Normalization preserves the dimension of the rational plane modular equation. -/
theorem topologicalKrullDim_rationalModularPolynomialPlaneNormalization :
    topologicalKrullDim (η).normalization = 1 :=
  ((η).fromNormalization.topologicalKrullDim_eq_of_isClosedMap_of_surjective
    (η).fromNormalization.isClosedMap).trans (topologicalKrullDim_rationalModularPolynomialPlane n)

/-- The normalization of the rational modular equation is a regular curve. -/
instance isRegular_rationalModularPolynomialPlaneNormalization : IsRegular (η).normalization := by
  have := LocallyOfFiniteType.isLocallyNoetherian (rationalModularPolynomialPlaneToSpec n)
  exact isRegular_normalization_fromSpecStalk_genericPoint
    (topologicalKrullDim_rationalModularPolynomialPlane n).le

/-- The normalized plane curve is smooth over the rational numbers. -/
instance smooth_rationalModularPolynomialPlaneNormalization :
    Smooth ((η).fromNormalization ≫ rationalModularPolynomialPlaneToSpec n) :=
  Scheme.Hom.smooth_of_isRegularLocalRing_stalk _

instance : CharZero (η).normalization.functionField :=
  (RingHom.charZero_iff (η).fromNormalization.functionFieldMap.hom.injective).mp inferInstance

local notation "J" => meromorphicJ
local notation "JN" => meromorphicJTransform (scaleGL n) val_det_scaleGL_pos

/-- The normalized rational plane curve has function field generated over the rationals by
the two meromorphic $j$-functions. -/
def rationalModularPolynomialNormalizationFunctionFieldEquiv :
    (η).normalization.functionField ≃ₐ[ℚ] IntermediateField.adjoin ℚ {J, JN} :=
  (η).fromNormalization.functionFieldEquiv.symm.toRatAlgEquiv.trans
    (rationalModularPolynomialPlaneFunctionFieldEquiv n)

/-- The function-field comparison on the normalization agrees with the plane comparison
on pullbacks of rational functions. -/
@[simp] theorem rationalModularPolynomialNormalizationFunctionFieldEquiv_functionFieldMap
    (x : (rationalModularPolynomialPlane n).functionField) :
    rationalModularPolynomialNormalizationFunctionFieldEquiv n
      ((η).fromNormalization.functionFieldMap x) =
      rationalModularPolynomialPlaneFunctionFieldEquiv n x := by
  simp [rationalModularPolynomialNormalizationFunctionFieldEquiv]

/-- At level one the modular equation is `V - U` (`modularPolynomial_one`), so its ideal is
generated by `Y - X`. -/
theorem rationalModularPolynomialPlaneIdeal_one :
    rationalModularPolynomialPlaneIdeal 1 = .span {Y - C X} := by
  simp [rationalModularPolynomialPlaneIdeal]

/-- At level one the modular equation is `V - U` (`modularPolynomial_one`), so projection to the
source coordinate identifies the level-one plane with the affine line. -/
def rationalModularPolynomialCoordinateRingOneEquiv :
    RationalModularPolynomialCoordinateRing 1 ≃ₐ[ℚ[X]] ℚ[X] :=
  (Ideal.quotientEquivAlgOfEq ℚ[X] rationalModularPolynomialPlaneIdeal_one).trans
    (quotientSpanXSubCAlgEquiv (X : ℚ[X]))

/-- Under the level-one identification both coordinates are $j$. A polynomial function
therefore restricts to its value on the diagonal. -/
@[simp] theorem rationalModularPolynomialCoordinateRingOneEquiv_mk (p : ℚ[X][Y]) :
    rationalModularPolynomialCoordinateRingOneEquiv
      (Ideal.Quotient.mk (rationalModularPolynomialPlaneIdeal 1) p) = p.eval X :=
  -- The coordinate ring is `AdjoinRoot Φ₁`, whose elements are classes in the quotient by
  -- `rationalModularPolynomialPlaneIdeal 1`, and `Ideal.quotientEquivAlgOfEq` sends a class to the
  -- class of the same polynomial (`Ideal.quotientEquivAlgOfEq_mk`). `rw` cannot make that step,
  -- because `AdjoinRoot` is not reducibly the quotient.
  quotientSpanXSubCAlgEquiv_mk (X : ℚ[X]) p

/-- At level one the normalization of the rational modular equation is already an isomorphism. -/
instance : IsIso ((rationalModularPolynomialPlane 1).fromSpecStalk
    (genericPoint (rationalModularPolynomialPlane 1))).fromNormalization := by
  have : IsNormalScheme (rationalModularPolynomialPlane 1) :=
    (isNormalScheme_Spec_iff _).mpr
      (.of_equiv rationalModularPolynomialCoordinateRingOneEquiv.symm.toRingEquiv)
  exact AlgebraicGeometry.IsModification.isIso_of_isFinite _

end TauCeti.ModularForm
