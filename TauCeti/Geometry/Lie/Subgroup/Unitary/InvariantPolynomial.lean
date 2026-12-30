/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Trace.Real
public import TauCeti.Geometry.Lie.Adjoint.InvariantPolynomial
public import TauCeti.Geometry.Lie.Subgroup.Unitary.GroupLieAlgebra

/-!
# The trace form of a closed subgroup of `U(n)` as an invariant polynomial

Let `G` be a closed subgroup of the unitary matrix group `U(n)` over `ℝ` or `ℂ`. The trace form
`f(X, Y) = Re tr(X Y)` on the Lie algebra of `G` is an invariant polynomial of degree two
(`ClosedSubgroup.reTraceInvariantPolynomial`): the trace polynomial
`TauCeti.Lie.traceInvariantPolynomial` of the matrix inclusion `ClosedSubgroup.matrixInclusionHom`
for the trace `Matrix.reTraceCLM`. It is minus the inner product `ClosedSubgroup.matrixTraceForm`.

The version for Mathlib's `Matrix.specialUnitaryGroup n 𝕜`, with its native smooth structure, is
`Matrix.specialUnitaryGroup.reTraceInvariantPolynomial`.

## Main definitions

* `ClosedSubgroup.matrixInclusionHom`: the inclusion of `G` in the matrices, as a homomorphism of
  monoids.
* `ClosedSubgroup.reTraceInvariantPolynomial`: the invariant polynomial `f(X, Y) = Re tr(X Y)`.

## Main results

* `ClosedSubgroup.reTraceInvariantPolynomial_apply_eq_neg_matrixTraceForm`: it is minus the inner
  product `ClosedSubgroup.matrixTraceForm`.

## References

* Johan L. Dupont, *Fibre Bundles and Chern–Weil Theory*, Lecture Notes Series 69, Aarhus
  University, 2003, Chapter 9 (invariant polynomials and their polarization).
-/

public section

noncomputable section

open Manifold TauCeti TauCeti.Lie
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

namespace ClosedSubgroup

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
  (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))

/-- The matrix inclusion of a closed unitary subgroup as a homomorphism of monoids. -/
def matrixInclusionHom : G →* Matrix n n 𝕜 :=
  (SubmonoidClass.subtype (Matrix.unitaryGroup n 𝕜)).comp (SubmonoidClass.subtype G)

/-- The matrix inclusion sends an element of `G` to its matrix. -/
@[simp]
theorem coe_matrixInclusionHom :
    ⇑G.matrixInclusionHom = fun g : G ↦ ((g : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) :=
  (rfl)

/-- The invariant polynomial `f(X, Y) = Re tr(X Y)` of degree two on the Lie algebra of a closed
subgroup `G` of `U(n)`. It is minus the inner product `ClosedSubgroup.matrixTraceForm`
(`ClosedSubgroup.reTraceInvariantPolynomial_apply_eq_neg_matrixTraceForm`). -/
def reTraceInvariantPolynomial : invariantPolynomials 𝓘(ℝ, G.modelSpace) G ℝ 2 :=
  traceInvariantPolynomial (I := 𝓘(ℝ, G.modelSpace)) G.matrixInclusionHom (Matrix.reTraceCLM n 𝕜)
    Matrix.reTraceCLM_mul_comm 2

/-- The invariant polynomial `f(X, Y) = Re tr(X Y)` of `G` is the trace polynomial of degree two of
its inclusion in the matrices, for the real part of the trace. -/
theorem reTraceInvariantPolynomial_def :
    G.reTraceInvariantPolynomial =
      traceInvariantPolynomial (I := 𝓘(ℝ, G.modelSpace)) G.matrixInclusionHom
        (Matrix.reTraceCLM n 𝕜) Matrix.reTraceCLM_mul_comm 2 :=
  (rfl)

/-- The invariant polynomial `f(X, Y) = Re tr(X Y)`, for the matrices of `X` and `Y` given by the
differential of the inclusion of `G` in the matrices. -/
theorem reTraceInvariantPolynomial_apply (X Y : G.modelSpace) :
    G.reTraceInvariantPolynomial.val ![X, Y] =
      RCLike.re (G.matrixInclusionDeriv X * G.matrixInclusionDeriv Y).trace := by
  rw [reTraceInvariantPolynomial_def, matrixInclusionDeriv_apply, matrixInclusionDeriv_apply,
    ← Matrix.reTraceCLM_apply, ← coe_matrixInclusionHom]
  exact traceInvariantPolynomial_two_apply G.matrixInclusionHom (Matrix.reTraceCLM n 𝕜)
    Matrix.reTraceCLM_mul_comm X Y

/-- The invariant polynomial `f(X, Y) = Re tr(X Y)` is minus the inner product
`ClosedSubgroup.matrixTraceForm` of the matrix Lie algebra. -/
theorem reTraceInvariantPolynomial_apply_eq_neg_matrixTraceForm (X Y : G.modelSpace) :
    G.reTraceInvariantPolynomial.val ![X, Y] =
      -G.matrixTraceForm (G.groupLieAlgebraEquivMatrixLieAlgebra X)
        (G.groupLieAlgebraEquivMatrixLieAlgebra Y) := by
  rw [reTraceInvariantPolynomial_apply, ← coe_groupLieAlgebraEquivMatrixLieAlgebra_apply,
    ← coe_groupLieAlgebraEquivMatrixLieAlgebra_apply]
  -- `matrixTraceForm` is stated for the product topology of the matrices, which agrees with that of
  -- the operator norm.
  have h := G.matrixTraceForm_apply (G.groupLieAlgebraEquivMatrixLieAlgebra X)
    (G.groupLieAlgebraEquivMatrixLieAlgebra Y)
  exact ((congrArg Neg.neg h).trans (neg_neg _)).symm

end ClosedSubgroup
