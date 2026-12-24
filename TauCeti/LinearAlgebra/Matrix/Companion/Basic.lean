/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.SuccPred
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# The companion matrix with a given last column

For a vector `a` of length `n`, `Matrix.companion a` is the `n × n` matrix with ones on the
subdiagonal, last column `a`, and zeros elsewhere. The companion matrices of polynomials
(`Polynomial.companion`) and of skew polynomials (`SkewPolynomial.companion`) are the cases in which
`a` consists of the negatives of the coefficients. If `Φ` is a semilinear map and
`Φ ^ n w = ∑ aᵢ Φ ^ i w`, then `Matrix.companion a` describes the action of `Φ` on the linear
combinations of `w, Φ w, …, Φ ^ (n - 1) w` (`LinearMap.sum_companion_mulVec_smul`).

## Main definitions

* `Matrix.companion`: the companion matrix with a given last column.

## Main results

* `Matrix.companion_mulVec_apply_zero`, `Matrix.companion_mulVec_apply_succ`: the action on
  column vectors,
  `(x₀, …, xₙ) ↦ (a₀ xₙ, x₀ + a₁ xₙ, …, xₙ₋₁ + aₙ xₙ)`.
* `Matrix.det_companion_succ`: the determinant is `(-1) ^ n * a₀` in size `n + 1`.
-/

public section

namespace Matrix

section Entries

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

end Entries

section MulVec

variable {R : Type*} [NonAssocSemiring R] {n : ℕ}

/-- The coordinate of index `0` of the product of a companion matrix and a column vector. -/
@[simp]
theorem companion_mulVec_apply_zero (a x : Fin (n + 1) → R) :
    (companion a *ᵥ x) 0 = a 0 * x (Fin.last n) := by
  simp [mulVec, dotProduct, Fin.sum_univ_castSucc]

/-- The coordinates of positive index of the product of a companion matrix and a column vector. -/
@[simp]
theorem companion_mulVec_apply_succ (a x : Fin (n + 1) → R) (i : Fin n) :
    (companion a *ᵥ x) i.succ = x i.castSucc + a i.succ * x (Fin.last n) := by
  simp [mulVec, dotProduct, Fin.sum_univ_castSucc]

end MulVec

/-- The determinant of a companion matrix of positive size is, up to a sign determined by the size,
the first entry of its last column. -/
@[simp]
theorem det_companion_succ {R : Type*} [CommRing R] {n : ℕ} (a : Fin (n + 1) → R) :
    (companion a).det = (-1) ^ n * a 0 := by
  -- the first row has only its last entry, whose minor is the identity matrix
  have hminor : (companion a).submatrix Fin.succ Fin.castSucc = 1 := by
    ext i j
    simp [Matrix.one_apply, eq_comm]
  rw [det_succ_row_zero, Fin.sum_univ_castSucc]
  simp [hminor]

end Matrix
