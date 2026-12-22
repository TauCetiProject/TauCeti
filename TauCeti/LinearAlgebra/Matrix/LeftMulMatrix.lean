/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Left multiplication matrices of the entries of a matrix

Let `S` be an algebra over a commutative semiring `R` with a finite basis `b`. A matrix `u` over
`S` acts on columns over `S`; reading every column in `b` turns this into the action of a matrix
over `R`, the block matrix whose `(i, j)` block is the matrix in `b` of left multiplication by
`u i j`. This is the block form of Mathlib's `Algebra.leftMulMatrix_mulVec_repr`.

## Main results

* `Algebra.comp_map_leftMulMatrix_mulVec_repr`: the coordinates in `b` of `u *ᵥ w` are those of
  `w` multiplied by the block matrix `Matrix.comp _ _ _ _ R (u.map (Algebra.leftMulMatrix b))`.
-/

public section

open Matrix

namespace Algebra

/-- **Coordinates of a matrix product over an algebra.** Multiplying a column `w` over `S` by a
matrix `u` multiplies its coordinates in a basis `b` by the matrix over `R` whose `(i, j)` block is
the matrix in `b` of left multiplication by `u i j`. -/
theorem comp_map_leftMulMatrix_mulVec_repr {R S : Type*} [CommSemiring R] [Semiring S]
    [Algebra R S] {m n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ R S) (u : Matrix m n S) (w : n → S) :
    Matrix.comp m n κ κ R (u.map (leftMulMatrix b)) *ᵥ (fun q ↦ b.repr (w q.1) q.2) =
      fun p ↦ b.repr ((u *ᵥ w) p.1) p.2 := by
  ext p
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ← leftMulMatrix_mulVec_repr]

end Algebra
