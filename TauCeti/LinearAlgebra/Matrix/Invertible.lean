/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Algebra.Ring.Invertible

/-!
# Invertibility of two in matrix rings

If `2` is invertible in a semiring `K`, it is invertible in the ring of square matrices over `K`
(`Matrix.instInvertibleTwo`), and multiplying a matrix by its inverse is the scalar action of
`⅟(2 : K)` (`Matrix.invOf_two_mul`).
-/

public section

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [Semiring K] [Invertible (2 : K)]

/-- `2` is invertible in the ring of square matrices over a semiring in which `2` is invertible. -/
instance instInvertibleTwo : Invertible (2 : Matrix n n K) :=
  TauCeti.invertibleTwoOfRingHom (scalar n)

/-- Multiplying a square matrix by the inverse of `2` in the matrix ring is the scalar action of the
inverse of `2` in the coefficients. -/
theorem invOf_two_mul [Invertible (2 : Matrix n n K)] (A : Matrix n n K) :
    ⅟(2 : Matrix n n K) * A = ⅟(2 : K) • A := by
  rw [← TauCeti.map_invOf_ofNat (scalar n) 2, scalar_apply, ← smul_eq_diagonal_mul]

end Matrix
