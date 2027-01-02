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
# Polynomial functions of the entries of a matrix

For a family of matrices `M : G → Matrix m n k` over a commutative semiring `k`, this file defines
the algebra `TauCeti.Matrix.entryPolynomialFunctions M` of the functions `G → k` given by
polynomials in the entries of `M g`.

When `G` is a monoid of matrices and `M` its inclusion, these are the polynomial functions on it.
The case of a submonoid `S` of the `m × m` matrices, such as a symplectic or special orthogonal
group, is `Submonoid.polynomialFunctions S`. The case of `GL n k`, whose elements are units of the
matrix ring rather than members of a submonoid of it, is
`TauCeti.Matrix.GeneralLinearGroup.polynomialFunctions`.

## Main definitions

* `TauCeti.Matrix.entryPolynomialFunctions`: the polynomial functions of the entries of a matrix
  depending on a parameter.
* `Submonoid.polynomialFunctions`: the polynomial functions on a submonoid of matrices.
-/

public section

namespace TauCeti.Matrix

variable {k G m n : Type*} [CommSemiring k]

/-- **The polynomial functions of the entries of `M g`**: the functions `G → k` obtained by
evaluating a polynomial at the entries of the matrix `M g`. -/
noncomputable def entryPolynomialFunctions (M : G → Matrix m n k) : Subalgebra k (G → k) :=
  (MvPolynomial.aeval fun (p : m × n) (g : G) ↦ M g p.1 p.2).range

variable {M : G → Matrix m n k}

/-- A function is polynomial in the entries of `M g` when some polynomial takes its values there. -/
theorem mem_entryPolynomialFunctions {a : G → k} :
    a ∈ entryPolynomialFunctions M ↔ ∃ P : MvPolynomial (m × n) k, ∀ g,
      a g = MvPolynomial.eval (fun p ↦ M g p.1 p.2) P := by
  have h (P : MvPolynomial (m × n) k) (g : G) :
      MvPolynomial.aeval (fun (p : m × n) (g : G) ↦ M g p.1 p.2) P g =
        MvPolynomial.eval (fun p ↦ M g p.1 p.2) P := by
    simpa [MvPolynomial.aeval_eq_eval] using MvPolynomial.comp_aeval_apply
      (fun (p : m × n) (g : G) ↦ M g p.1 p.2) (Pi.evalAlgHom k (fun _ : G ↦ k) g) P
  simp only [entryPolynomialFunctions, AlgHom.mem_range, funext_iff, h, eq_comm]

/-- The entries of `M g` are polynomial functions of them. -/
@[simp]
theorem entry_mem_entryPolynomialFunctions (i : m) (j : n) :
    (fun g ↦ M g i j) ∈ entryPolynomialFunctions M :=
  mem_entryPolynomialFunctions.mpr ⟨.X (i, j), fun g ↦ by simp⟩

end TauCeti.Matrix

namespace Submonoid

variable {k m : Type*} [CommSemiring k] [Fintype m] [DecidableEq m]

/-- **The polynomial functions on a monoid `S` of matrices**: the functions `S → k` obtained by
evaluating a polynomial in the matrix entries. -/
noncomputable def polynomialFunctions (S : Submonoid (Matrix m m k)) : Subalgebra k (S → k) :=
  TauCeti.Matrix.entryPolynomialFunctions fun g : S ↦ (g : Matrix m m k)

variable {S : Submonoid (Matrix m m k)}

/-- A function is polynomial when some polynomial in the matrix entries takes its values. -/
theorem mem_polynomialFunctions {a : S → k} :
    a ∈ S.polynomialFunctions ↔ ∃ P : MvPolynomial (m × m) k, ∀ g : S,
      a g = MvPolynomial.eval (fun p ↦ (g : Matrix m m k) p.1 p.2) P :=
  TauCeti.Matrix.mem_entryPolynomialFunctions

/-- The matrix entries are polynomial functions. -/
@[simp]
theorem entry_mem_polynomialFunctions (i j : m) :
    (fun g : S ↦ (g : Matrix m m k) i j) ∈ S.polynomialFunctions :=
  TauCeti.Matrix.entry_mem_entryPolynomialFunctions i j

end Submonoid
