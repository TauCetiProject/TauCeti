/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The companion matrix with a given last column

For a vector `a` of length `n`, `Matrix.companion a` is the `n × n` matrix with ones on the
subdiagonal, last column `a`, and zeros elsewhere. The companion matrices of polynomials
(`Polynomial.companion`) and of skew polynomials (`SkewPolynomial.companion`) are the cases in which
`a` consists of the negatives of the coefficients, and the semilinear companion map
`LinearMap.companionMap` is the action of this matrix.

## Main definitions

* `Matrix.companion`: the companion matrix with a given last column.
-/

public section

namespace Matrix

variable {R : Type*} [Zero R] [One R] {n : ℕ}

/-- **The companion matrix** with last column `a`: the square matrix with ones on the subdiagonal,
last column `a`, and zeros elsewhere. -/
def companion (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  of fun i j ↦ if (i : ℕ) = j + 1 then 1 else if (j : ℕ) + 1 = n then a i else 0

/-- The entries of the companion matrix. The comparisons are between natural numbers, so no index
wraps around. -/
protected theorem companion_apply (a : Fin n → R) (i j : Fin n) :
    companion a i j = if (i : ℕ) = j + 1 then 1 else if (j : ℕ) + 1 = n then a i else 0 :=
  (rfl)

/-- Before the last column, the companion matrix sends a coordinate vector to the next one. -/
@[simp]
theorem companion_apply_castSucc (a : Fin (n + 1) → R) (i : Fin (n + 1)) (j : Fin n) :
    companion a i j.castSucc = if j.succ = i then 1 else 0 := by
  simp [Matrix.companion_apply, j.isLt.ne, Fin.ext_iff, eq_comm]

/-- The last column of the companion matrix of `a` is `a`. -/
@[simp]
theorem companion_apply_last (a : Fin (n + 1) → R) (i : Fin (n + 1)) :
    companion a i (Fin.last n) = a i := by
  simp [Matrix.companion_apply, i.isLt.ne]

end Matrix
