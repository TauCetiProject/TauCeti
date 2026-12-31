/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.PlaneCurve.Basic
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-!
# Smooth projective plane curves

Let `G` be a homogeneous polynomial over a field `k`. If every projective zero of `G` over
an algebraically closed extension has a nonzero partial derivative, then the scheme
`projectivePlaneCurve hG` is smooth of relative dimension one over `k`.

For an irreducible equation this gives a regular proper integral curve, whose function field
is an algebraic function field of one variable. Its codimension-one local rings are DVRs, so
its closed points can be used in the point–place dictionary. No perfectness assumption on `k`
or restriction on the degree or characteristic is needed.

## Main results

* `projectivePlaneCurve.smoothOfRelativeDimension`: nonsingularity of the homogeneous equation
  gives scheme-theoretic smoothness of relative dimension one.
* `projectivePlaneCurve.isCurveOver`: an irreducible nonsingular equation defines a curve.
* `projectivePlaneCurve.isDiscreteValuationRing_stalk`: the codimension-one local rings are DVRs.
* `projectivePlaneCurve.isFunctionField`: the scheme's function field is a function field.

## References

* W. Fulton, *Algebraic Curves*, Chapter 5, Section 1.
* Stacks Project, Tag 00T7.

Smoothness is the Jacobian criterion
`TauCeti.AlgebraicGeometry.projectiveHypersurface.smoothOfRelativeDimension_of_span_eq_top`, applied
to the affine gradient criterion
`MvPolynomial.IsHomogeneous.forall_exists_aeval_pderiv_ne_zero_iff`.
-/

public section

open CategoryTheory AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace TauCeti.AlgebraicGeometry.projectivePlaneCurve

variable {k : Type u} [Field k] {K : Type*} [Field K] [Algebra k K] [IsAlgClosed K]
  {G : MvPolynomial (Fin 3) k} {d : ℕ} (hG : G.IsHomogeneous d)
  (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ j, aeval b (pderiv j G) ≠ 0)

include hsm

/-- **A nonsingular projective plane equation defines a smooth scheme of relative dimension
one.** Nonsingularity is tested over any algebraically closed extension of the base field.
The characteristic may divide the degree. -/
theorem smoothOfRelativeDimension :
    SmoothOfRelativeDimension 1 (projectivePlaneCurve hG ↘ Spec (.of k)) :=
  projectiveHypersurface.smoothOfRelativeDimension_of_span_eq_top hG
    (hG.forall_exists_aeval_pderiv_ne_zero_iff.mp hsm)

/-- All local rings of a nonsingular projective plane curve over a field are regular. -/
theorem isRegularLocalRing_stalk (x : projectivePlaneCurve hG) :
    IsRegularLocalRing ((projectivePlaneCurve hG).presheaf.stalk x) := by
  have := smoothOfRelativeDimension hG hsm
  have := SmoothOfRelativeDimension.smooth 1 (projectivePlaneCurve hG ↘ Spec (.of k))
  exact isRegularLocalRing_stalk_of_smooth (projectivePlaneCurve hG ↘ Spec (.of k)) x

/-- A nonempty nonsingular projective plane curve has dimension one. -/
theorem topologicalKrullDim_eq_one [Nonempty (projectivePlaneCurve hG)] :
    topologicalKrullDim (projectivePlaneCurve hG) = 1 := by
  have := smoothOfRelativeDimension hG hsm
  exact topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (projectivePlaneCurve hG ↘ Spec (.of k))

/-- At every codimension-one point of a nonsingular projective plane curve, the local
ring is a discrete valuation ring. -/
theorem isDiscreteValuationRing_stalk (x : CodimensionOnePoint (projectivePlaneCurve hG)) :
    have := isRegularLocalRing_stalk hG hsm (x : projectivePlaneCurve hG)
    IsDiscreteValuationRing ((projectivePlaneCurve hG).presheaf.stalk
      (x : projectivePlaneCurve hG)) := by
  have : ∀ y : projectivePlaneCurve hG,
      IsRegularLocalRing ((projectivePlaneCurve hG).presheaf.stalk y) :=
    isRegularLocalRing_stalk hG hsm
  infer_instance

variable [Fact (Irreducible G)]

/-- An irreducible nonsingular homogeneous plane equation defines an integral proper curve. -/
theorem isCurveOver : (projectivePlaneCurve hG).IsCurveOver k where
  topologicalKrullDim_eq_one := topologicalKrullDim_eq_one hG hsm

/-- The function field of the scheme of an irreducible nonsingular plane equation is an
algebraic function field of one variable over the base field. -/
theorem isFunctionField : IsFunctionField k (projectivePlaneCurve hG).functionField := by
  have := isCurveOver hG hsm
  exact Scheme.IsCurveOver.isFunctionField

end TauCeti.AlgebraicGeometry.projectivePlaneCurve
