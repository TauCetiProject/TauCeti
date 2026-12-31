/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Matrix.Diagonal

/-!
# Restricting polynomials in the matrix entries to the diagonal matrices

A polynomial in the entries of an `n × n` matrix restricts to a polynomial in the diagonal entries:
substitute the diagonal matrix of variables for the generic matrix. The value of the restriction at
`t` is the value of the given polynomial at the diagonal matrix with entries `t`.

## Main results

* `Matrix.aeval_aeval_diagonal_X`: evaluating the restriction.

## References

* The statement is adapted from `eval_diagRestrict` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/GLRepresentation/SpecialLinear/CharacterSL.lean`, by Colin Defant
  (Apache-2.0).
-/

public section

open MvPolynomial

namespace Matrix

/-- **Restricting a polynomial in the matrix entries to the diagonal matrices.** Substituting the
diagonal matrix of variables into `P` gives a polynomial in the diagonal entries, whose value at `t`
is the value of `P` at the diagonal matrix with entries `t`. -/
theorem aeval_aeval_diagonal_X {n R S : Type*} [DecidableEq n] [CommSemiring R] [CommSemiring S]
    [Algebra R S] (t : n → S) (P : MvPolynomial (n × n) R) :
    aeval t (aeval (fun ij => (diagonal X : Matrix n n (MvPolynomial n R)) ij.1 ij.2) P) =
      aeval (fun ij => (diagonal t : Matrix n n S) ij.1 ij.2) P := by
  rw [comp_aeval_apply]
  congr! 2 with ij
  simp [diagonal_apply, apply_ite (aeval t)]

end Matrix
