/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing
import TauCeti.Analysis.Matrix.PosDef

/-!
# Polynomial identities on the positive-definite cone

Let `b` be a real basis of the space `selfAdjoint.submodule ℝ (Matrix n n 𝕜)` of real symmetric
(`𝕜 = ℝ`) or complex Hermitian (`𝕜 = ℂ`) matrices. A polynomial identity in the linear
coordinates `b.repr X` that holds for every positive-definite `X` is an identity of formal
polynomials, so it holds for every self-adjoint `X`: the positive-definite cone is a nonempty open
subset of this space (`Matrix.isOpen_setOfPred_posDef_selfAdjoint`), on which polynomials are
determined (`Module.Basis.mvPolynomial_funext_of_isOpen`).

This is how identities between determinants and characteristic polynomials of matrices built from
`X`, first proved on the cone with the help of square roots, inverses or triangular
decompositions, extend to all self-adjoint matrices. Agreement on an arbitrary subset of the cone
is not enough in general: when `n` has at least two elements, the real part of an off-diagonal
entry and `0` agree on the diagonal positive-definite matrices.

## Main declarations

* `Module.Basis.mvPolynomial_funext_of_forall_posDef` — two real polynomials in the coordinates
  of a basis of the self-adjoint matrices are equal once they agree at every positive-definite
  matrix.
-/

public section

open scoped ComplexOrder

namespace Module.Basis

variable {n 𝕜 ι : Type*} [Finite n] [RCLike 𝕜]

/-- Two real polynomials in the coordinates of a basis `b` of the self-adjoint matrices are equal
once their evaluations at `b.repr X` agree for every positive-definite `X`. -/
theorem mvPolynomial_funext_of_forall_posDef
    (b : Module.Basis ι ℝ (selfAdjoint.submodule ℝ (Matrix n n 𝕜))) {p q : MvPolynomial ι ℝ}
    (h : ∀ X : selfAdjoint.submodule ℝ (Matrix n n 𝕜), (X : Matrix n n 𝕜).PosDef →
      MvPolynomial.eval (b.repr X) p = MvPolynomial.eval (b.repr X) q) :
    p = q := by
  classical
  have : Finite ι := Module.Finite.finite_basis b
  exact b.mvPolynomial_funext_of_isOpen Matrix.isOpen_setOfPred_posDef_selfAdjoint
    ⟨⟨1, Matrix.isHermitian_one⟩, Matrix.PosDef.one⟩ h

end Module.Basis
