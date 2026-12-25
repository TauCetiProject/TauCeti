/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Plane.Projection
public import TauCeti.AlgebraicGeometry.Normalization.Modification
public import TauCeti.AlgebraicGeometry.Normalization.Regular
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.FunctionField
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import Mathlib.Algebra.Algebra.Hom.Rat
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Finite
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Normalization of the rational modular-polynomial plane curve

The normalization of the rational plane curve in its function field is a regular curve, smooth over
`ℚ`, finite over the plane curve and an isomorphism over a dense open. Its function field is
generated over `ℚ` by $j(τ)$ and $j(nτ)$. At level one the equation is the diagonal, so the
normalization maps isomorphically to the plane curve.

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

local notation "η" => Scheme.fromSpecStalk (modularPolynomialPlane n ℚ)
  (genericPoint (modularPolynomialPlane n ℚ))

/-- The normalization morphism of the rational plane modular equation is finite. -/
instance isFinite_rationalModularPolynomialPlaneNormalization : IsFinite (η).fromNormalization :=
  isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (modularPolynomialPlaneToSpec n ℚ)

/-- Normalization preserves the dimension of the rational plane modular equation. -/
theorem topologicalKrullDim_rationalModularPolynomialPlaneNormalization :
    topologicalKrullDim (η).normalization = 1 :=
  ((η).fromNormalization.topologicalKrullDim_eq_of_isClosedMap_of_surjective
    (η).fromNormalization.isClosedMap).trans (topologicalKrullDim_modularPolynomialPlane n ℚ)

/-- The normalization of the rational modular equation is a regular curve. -/
instance isRegular_rationalModularPolynomialPlaneNormalization : IsRegular (η).normalization := by
  have := LocallyOfFiniteType.isLocallyNoetherian (modularPolynomialPlaneToSpec n ℚ)
  exact isRegular_normalization_fromSpecStalk_genericPoint
    (topologicalKrullDim_modularPolynomialPlane n ℚ).le

/-- The normalized plane curve is smooth over the rational numbers. -/
instance smooth_rationalModularPolynomialPlaneNormalization :
    Smooth ((η).fromNormalization ≫ modularPolynomialPlaneToSpec n ℚ) :=
  Scheme.Hom.smooth_of_isRegularLocalRing_stalk _

/-- The function field of the normalized rational plane curve has characteristic zero, which makes
it a `ℚ`-algebra. -/
instance : CharZero (η).normalization.functionField :=
  (RingHom.charZero_iff (η).fromNormalization.functionFieldMap.hom.injective).mp
    (algebraRat.charZero _)

local notation "J" => meromorphicJ
local notation "JN" => meromorphicJTransform (scaleGL n) val_det_scaleGL_pos

/-- The normalized rational plane curve has function field generated over the rationals by
the two meromorphic $j$-functions. -/
def rationalModularPolynomialNormalizationFunctionFieldEquiv :
    (η).normalization.functionField ≃ₐ[ℚ] IntermediateField.adjoin ℚ {J, JN} :=
  (η).fromNormalization.functionFieldEquiv.symm.toRatAlgEquiv.trans
    (modularPolynomialPlaneFunctionFieldEquiv n ℚ)

/-- The function-field comparison on the normalization agrees with the plane comparison
on pullbacks of rational functions. -/
@[simp] theorem rationalModularPolynomialNormalizationFunctionFieldEquiv_functionFieldMap
    (x : (modularPolynomialPlane n ℚ).functionField) :
    rationalModularPolynomialNormalizationFunctionFieldEquiv n
      ((η).fromNormalization.functionFieldMap x) =
      modularPolynomialPlaneFunctionFieldEquiv n ℚ x := by
  simp [rationalModularPolynomialNormalizationFunctionFieldEquiv]

/-- At level one the normalization of the rational modular equation is already an isomorphism. -/
instance : IsIso ((modularPolynomialPlane 1 ℚ).fromSpecStalk
    (genericPoint (modularPolynomialPlane 1 ℚ))).fromNormalization := by
  have : IsNormalScheme (modularPolynomialPlane 1 ℚ) :=
    (isNormalScheme_Spec_iff _).mpr
      (.of_equiv (modularPolynomialCoordinateRingOneEquiv ℚ).symm.toRingEquiv)
  exact AlgebraicGeometry.IsModification.isIso_of_isFinite _

end TauCeti.ModularForm
