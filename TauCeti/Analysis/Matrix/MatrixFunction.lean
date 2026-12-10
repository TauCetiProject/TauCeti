/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.LinearAlgebra.Matrix.PrimaryFunction.Basic
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# The matrix function of a scalar function

For a scalar function `f` on a nontrivially normed field `𝕜` and a square matrix `A`, the matrix
function `TauCeti.matrixFunction f A` is the primary matrix function `TauCeti.primaryFunction` of
the jet `μ ↦ j ↦ f⁽ʲ⁾(μ)` of iterated derivatives of `f`. When `𝕜` is algebraically closed of
characteristic zero, such as `ℂ`, it depends on `f` only through the derivatives `f⁽ʲ⁾(μ)` at the
eigenvalues `μ` of `A` of orders below the index of `μ` (`TauCeti.primaryFunction_eq_iff`), so it
is Higham's matrix function whenever `f` is differentiable often enough at the spectrum, for
instance when `f` is holomorphic on a neighbourhood of the spectrum of a complex matrix.

Over a field that is not algebraically closed, such as `ℝ`, the spectrum `spectrum 𝕜 A` can miss
eigenvalues of `A` (a real rotation matrix has empty real spectrum), so `matrixFunction f A` is
the value at `A` of an arbitrarily chosen interpolant and need not be Higham's `f(A)`.

For a polynomial function the matrix function is the value of the polynomial at the matrix
(`TauCeti.matrixFunction_polynomial`); in particular `f(A) = A` for the identity and `f(A) = c`
for a constant function `c`.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, Def. 1.4, p. 5.
-/

public section

open Matrix Polynomial

namespace TauCeti

variable {𝕜 n : Type*} [NontriviallyNormedField 𝕜] [Fintype n] [DecidableEq n]

/-- The *matrix function* `f(A)` of a scalar function `f`: the primary matrix function of the jet
of iterated derivatives of `f`, so that `f⁽ʲ⁾(μ)` is used at each eigenvalue `μ` of `A` for every
`j` below the index of `μ`. It is Higham's matrix function when `𝕜` is algebraically closed of
characteristic zero, such as `ℂ`, and `f` has derivatives of every order below the index at each
eigenvalue (for instance `f` holomorphic near the spectrum); otherwise Higham's `f(A)` is
undefined and `iteratedDeriv` supplies junk values. Over other fields the spectrum in `𝕜` can miss
eigenvalues of `A`, and then the value depends on the choice of interpolant and need not be
Higham's. -/
noncomputable def matrixFunction (f : 𝕜 → 𝕜) (A : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  primaryFunction A fun μ j ↦ iteratedDeriv j f μ

theorem matrixFunction_def (f : 𝕜 → 𝕜) (A : Matrix n n 𝕜) :
    matrixFunction f A = primaryFunction A fun μ j ↦ iteratedDeriv j f μ :=
  (rfl)

variable [IsAlgClosed 𝕜] [CharZero 𝕜]

/-- The matrix function of a polynomial function is the value of the polynomial at the matrix. -/
@[simp]
theorem matrixFunction_polynomial (p : 𝕜[X]) (A : Matrix n n 𝕜) :
    matrixFunction (fun x ↦ p.eval x) A = aeval A p := by
  simp only [matrixFunction_def, Polynomial.iteratedDeriv]
  exact primaryFunction_eval_iterate_derivative A p

/-- The matrix function of the identity is the matrix itself. -/
@[simp]
theorem matrixFunction_id (A : Matrix n n 𝕜) : matrixFunction id A = A := by
  simpa [Function.id_def] using matrixFunction_polynomial X A

/-- The matrix function of a constant function `c` is the scalar matrix `c`. -/
@[simp]
theorem matrixFunction_const (c : 𝕜) (A : Matrix n n 𝕜) :
    matrixFunction (fun _ ↦ c) A = algebraMap 𝕜 (Matrix n n 𝕜) c := by
  simpa using matrixFunction_polynomial (C c) A

end TauCeti
