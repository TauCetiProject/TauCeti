/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Matrices with appended rows

The matrix `[B₁ | B₂]` with columns indexed by `Fin (n₁ + n₂)` can be written row by row as
`Matrix.of fun i ↦ Fin.append (B₁ i) (B₂ i)`. This is the form in which systematic generator
matrices `[I | A]` of linear codes with ordered coordinates are given.

## Main results

* `Matrix.vecMul_of_append`: the product of a row vector `v` with `[B₁ | B₂]` is `v B₁` followed
  by `v B₂`.
-/

public section

namespace Matrix

/-- Multiplying a row vector by the matrix whose rows are those of `B₁` followed by those of `B₂`
appends its products with `B₁` and `B₂`. -/
theorem vecMul_of_append {R m : Type*} [NonUnitalNonAssocSemiring R] [Fintype m] {n₁ n₂ : ℕ}
    (v : m → R) (B₁ : Matrix m (Fin n₁) R) (B₂ : Matrix m (Fin n₂) R) :
    v ᵥ* (of fun i ↦ Fin.append (B₁ i) (B₂ i)) = Fin.append (v ᵥ* B₁) (v ᵥ* B₂) := by
  ext j
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j <;> simp [vecMul, dotProduct]

end Matrix
