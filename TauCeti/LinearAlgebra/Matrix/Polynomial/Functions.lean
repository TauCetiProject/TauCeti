/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Matrix.Mul

/-!
# Polynomial functions on a monoid of matrices

For a submonoid `S` of the `m × m` matrices over a commutative semiring `k`, such as a symplectic or
special orthogonal group, this file defines the algebra `Submonoid.polynomialFunctions S` of the
functions `S → k` given by polynomials in the matrix entries.

The corresponding algebra for `GL n k`, whose elements are units of the matrix ring rather than
members of a submonoid of it, is `TauCeti.Matrix.GeneralLinearGroup.polynomialFunctions`.

## Main definitions

* `Submonoid.polynomialFunctions`: the polynomial functions on a submonoid of matrices.
-/

public section

namespace Submonoid

variable {k m : Type*} [CommSemiring k] [Fintype m] [DecidableEq m]

/-- **The polynomial functions on a monoid `S` of matrices**: the functions `S → k` obtained by
evaluating a polynomial in the matrix entries. -/
noncomputable def polynomialFunctions (S : Submonoid (Matrix m m k)) : Subalgebra k (S → k) :=
  (MvPolynomial.aeval fun p : m × m ↦ fun g : S ↦ (g : Matrix m m k) p.1 p.2).range

variable {S : Submonoid (Matrix m m k)}

/-- A function is polynomial when some polynomial in the matrix entries takes its values. -/
theorem mem_polynomialFunctions {a : S → k} :
    a ∈ S.polynomialFunctions ↔ ∃ P : MvPolynomial (m × m) k, ∀ g : S,
      a g = MvPolynomial.eval (fun p ↦ (g : Matrix m m k) p.1 p.2) P := by
  have h (P : MvPolynomial (m × m) k) (g : S) :
      MvPolynomial.aeval (fun p : m × m ↦ fun g : S ↦ (g : Matrix m m k) p.1 p.2) P g =
        MvPolynomial.eval (fun p ↦ (g : Matrix m m k) p.1 p.2) P := by
    simpa [MvPolynomial.aeval_eq_eval] using MvPolynomial.comp_aeval_apply
      (fun p : m × m ↦ fun g : S ↦ (g : Matrix m m k) p.1 p.2)
      (Pi.evalAlgHom k (fun _ : S ↦ k) g) P
  simp only [polynomialFunctions, AlgHom.mem_range, funext_iff, h, eq_comm]

/-- The matrix entries are polynomial functions. -/
@[simp]
theorem entry_mem_polynomialFunctions (i j : m) :
    (fun g : S ↦ (g : Matrix m m k) i j) ∈ S.polynomialFunctions :=
  mem_polynomialFunctions.mpr ⟨.X (i, j), fun g ↦ by simp⟩

end Submonoid
