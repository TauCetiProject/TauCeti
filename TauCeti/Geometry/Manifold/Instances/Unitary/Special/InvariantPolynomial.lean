/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Trace.Real
public import TauCeti.Geometry.Lie.Adjoint.InvariantPolynomial
public import TauCeti.Geometry.Manifold.Instances.Unitary.Special

/-!
# The trace form of `SU(n)` as an invariant polynomial

For `𝕜 = ℝ` or `ℂ`, the trace form `f(X, Y) = Re tr(X Y)` on the Lie algebra of
`Matrix.specialUnitaryGroup n 𝕜` is an invariant polynomial of degree two
(`Matrix.specialUnitaryGroup.reTraceInvariantPolynomial`): the trace polynomial
`TauCeti.Lie.traceInvariantPolynomial` of the inclusion in the matrices for the trace
`Matrix.reTraceCLM`. As for the smooth structure of `SU(n)`, matrices carry the `ℓ²` operator norm.

The version for the closed subgroups of `U(n)`, whose smooth structure is taken for the `L∞`
operator norm, is `ClosedSubgroup.reTraceInvariantPolynomial`.

## Main definitions

* `Matrix.specialUnitaryGroup.reTraceInvariantPolynomial`: the invariant polynomial
  `f(X, Y) = Re tr(X Y)` of `SU(n)`.

## References

* Johan L. Dupont, *Fibre Bundles and Chern–Weil Theory*, Lecture Notes Series 69, Aarhus
  University, 2003, Chapter 9 (invariant polynomials and their polarization).
-/

public section

noncomputable section

open Manifold TauCeti
open scoped ContDiff Matrix.Norms.L2Operator

namespace Matrix.specialUnitaryGroup

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable (n 𝕜 : Type*) [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The invariant polynomial `f(X, Y) = Re tr(X Y)` of degree two on the Lie algebra of `SU(n)`. -/
def reTraceInvariantPolynomial :
    Lie.invariantPolynomials (model n 𝕜) (specialUnitaryGroup n 𝕜) ℝ 2 :=
  Lie.traceInvariantPolynomial (I := model n 𝕜) (specialUnitaryGroup n 𝕜).subtype (reTraceCLM n 𝕜)
    reTraceCLM_mul_comm 2

/-- The invariant polynomial `f(X, Y) = Re tr(X Y)` of `SU(n)` is the trace polynomial of degree two
of its inclusion in the matrices, for the real part of the trace. -/
theorem reTraceInvariantPolynomial_def :
    reTraceInvariantPolynomial n 𝕜 =
      Lie.traceInvariantPolynomial (I := model n 𝕜) (specialUnitaryGroup n 𝕜).subtype
        (reTraceCLM n 𝕜) reTraceCLM_mul_comm 2 :=
  (rfl)

/-- The invariant polynomial `f(X, Y) = Re tr(X Y)`, for the matrices of `X` and `Y` given by the
differential of the inclusion of `SU(n)` in the matrices. -/
theorem reTraceInvariantPolynomial_apply
    (X Y : GroupLieAlgebra (model n 𝕜) (specialUnitaryGroup n 𝕜)) :
    (reTraceInvariantPolynomial n 𝕜).val ![X, Y] =
      RCLike.re (mvfderiv (model n 𝕜) (Subtype.val : specialUnitaryGroup n 𝕜 → Matrix n n 𝕜) 1 X *
        mvfderiv (model n 𝕜) (Subtype.val : specialUnitaryGroup n 𝕜 → Matrix n n 𝕜) 1 Y).trace := by
  rw [reTraceInvariantPolynomial_def, ← reTraceCLM_apply, ← Submonoid.coe_subtype]
  -- `reTraceCLM` is stated for the product topology of the matrices, which agrees with that of the
  -- `ℓ²` operator norm.
  exact Lie.traceInvariantPolynomial_two_apply (I := model n 𝕜) (specialUnitaryGroup n 𝕜).subtype
    (reTraceCLM n 𝕜) reTraceCLM_mul_comm X Y

end Matrix.specialUnitaryGroup
