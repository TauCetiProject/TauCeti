/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import TauCeti.LinearAlgebra.Matrix.Defs

/-!
# The block-diagonal matrix `diag(c, B)` of size `m + 1`

A scalar `c` and a square matrix `B` of size `m` give the block-diagonal matrix `diag(c, B)` of
size `m + 1`, with `c` in the corner indexed by `0` and `B` on the indices `Fin.succ`. This file
builds it and shows that it multiplies blockwise and commutes with the star operation. No
commutativity is assumed, so the construction applies to quaternionic matrices.

`TauCeti/LinearAlgebra/Matrix/UnitaryGroup/CornerBlock.lean` deduces from this the block-diagonal
embedding `U(1) × U(m) → U(m + 1)`.

## Main definitions

* `Matrix.fromBlocksFinSucc`: assembles a matrix from its top-left entry, the rest of the
  first row and column, and its trailing block.
* `Matrix.cornerBlockSucc`: the block-diagonal matrix `diag(c, B)` of size `m + 1`, with the scalar
  `c` in the corner indexed by `0`.

## Main results

* `Matrix.fromBlocksFinSucc_zero_mul_fromBlocksFinSucc_zero`: with zeros in the rest of
  the first row and column, `Matrix.fromBlocksFinSucc` multiplies blockwise, for rectangular
  trailing blocks. `Matrix.cornerBlockSucc_eq_fromBlocksFinSucc`: `diag(c, B)` is the case of a
  square block.
* `Matrix.cornerBlockSucc_inj`: `diag(c, B)` determines `c` and `B`;
  `Matrix.submatrix_succ_succ_cornerBlockSucc`: removing its first row and column leaves `B`.
* `Matrix.cornerBlockSucc_mul_cornerBlockSucc`, `Matrix.cornerBlockSucc_one`,
  `Matrix.star_cornerBlockSucc`: `diag(c, B)` is multiplicative and unital, and commutes with the
  star operation, blockwise.
* `Matrix.cornerBlockSucc_mulVec_cons`: `diag(c, B)` acts blockwise on vectors `Fin.cons a v`.
* `Matrix.cornerBlockSucc_diagonal`, `Matrix.det_cornerBlockSucc`: `diag(c, diag(d))` is diagonal,
  and over a commutative ring `diag(c, B)` has determinant `c * det B`.
* `Matrix.cornerBlockSucc_transvection`: `diag(1, T)` is a transvection for a transvection `T`.
-/

public section

open scoped Matrix

namespace Matrix

variable {α : Type*} {m n : ℕ} in
/-- Assemble a matrix from its top-left entry, the rest of its first row and column, and its
trailing block. -/
def fromBlocksFinSucc (a : α) (row : Fin n → α) (col : Fin m → α) (A : Matrix (Fin m) (Fin n) α) :
    Matrix (Fin (m + 1)) (Fin (n + 1)) α :=
  of (Fin.cons (Fin.cons a row) fun i ↦ Fin.cons (col i) (A i))

section FromBlocksFinSucc

variable {α : Type*} {m n : ℕ}
  (a : α) (row : Fin n → α) (col : Fin m → α) (A : Matrix (Fin m) (Fin n) α)

/-- The first row is prepended to the rows obtained by prepending the column entries to `A`. -/
theorem fromBlocksFinSucc_def :
    fromBlocksFinSucc a row col A = of (Fin.cons (Fin.cons a row) fun i ↦ Fin.cons (col i) (A i)) :=
  (rfl)

@[simp]
theorem fromBlocksFinSucc_zero_zero : fromBlocksFinSucc a row col A 0 0 = a :=
  (rfl)

@[simp]
theorem fromBlocksFinSucc_zero_succ (j : Fin n) : fromBlocksFinSucc a row col A 0 j.succ = row j :=
  (rfl)

@[simp]
theorem fromBlocksFinSucc_succ_zero (i : Fin m) : fromBlocksFinSucc a row col A i.succ 0 = col i :=
  (rfl)

@[simp]
theorem fromBlocksFinSucc_succ_succ (i : Fin m) (j : Fin n) :
    fromBlocksFinSucc a row col A i.succ j.succ = A i j :=
  (rfl)

/-- Block-diagonal matrices with a corner entry and a rectangular trailing block multiply
blockwise. -/
@[simp]
theorem fromBlocksFinSucc_zero_mul_fromBlocksFinSucc_zero [NonUnitalNonAssocSemiring α]
    {l : ℕ} (a b : α) (A : Matrix (Fin l) (Fin m) α) (B : Matrix (Fin m) (Fin n) α) :
    fromBlocksFinSucc a 0 0 A * fromBlocksFinSucc b 0 0 B =
      fromBlocksFinSucc (a * b) 0 0 (A * B) := by
  refine ext_fin_succ ?_ (fun j ↦ ?_) (fun i ↦ ?_) (fun i j ↦ ?_) <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

end FromBlocksFinSucc

variable {α : Type*} {m : ℕ}

section Zero

variable [Zero α]

/-- The block-diagonal matrix `diag(c, B)` of size `m + 1`, with `c` in the corner indexed by `0`
and `B` on the indices `Fin.succ`. -/
def cornerBlockSucc (c : α) (B : Matrix (Fin m) (Fin m) α) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) α :=
  fromBlocksFinSucc c 0 0 B

/-- `diag(c, B)` is the matrix assembled from the corner entry `c`, zeros in the rest of its first
row and column, and the trailing block `B`. -/
theorem cornerBlockSucc_eq_fromBlocksFinSucc (c : α) (B : Matrix (Fin m) (Fin m) α) :
    cornerBlockSucc c B = fromBlocksFinSucc c 0 0 B :=
  (rfl)

/-- Defining formula for `Matrix.cornerBlockSucc` in terms of `Fin.cons`. -/
theorem cornerBlockSucc_def (c : α) (B : Matrix (Fin m) (Fin m) α) :
    cornerBlockSucc c B = of (Fin.cons (Fin.cons c 0) fun i ↦ Fin.cons 0 (B i)) :=
  (rfl)

@[simp]
theorem cornerBlockSucc_zero_zero (c : α) (B : Matrix (Fin m) (Fin m) α) :
    cornerBlockSucc c B 0 0 = c :=
  (rfl)

@[simp]
theorem cornerBlockSucc_zero_succ (c : α) (B : Matrix (Fin m) (Fin m) α) (j : Fin m) :
    cornerBlockSucc c B 0 j.succ = 0 :=
  (rfl)

@[simp]
theorem cornerBlockSucc_succ_zero (c : α) (B : Matrix (Fin m) (Fin m) α) (i : Fin m) :
    cornerBlockSucc c B i.succ 0 = 0 :=
  (rfl)

@[simp]
theorem cornerBlockSucc_succ_succ (c : α) (B : Matrix (Fin m) (Fin m) α) (i j : Fin m) :
    cornerBlockSucc c B i.succ j.succ = B i j :=
  (rfl)

/-- The block-diagonal matrix `diag(c, B)` determines its blocks `c` and `B`. -/
@[simp]
theorem cornerBlockSucc_inj {c c' : α} {B B' : Matrix (Fin m) (Fin m) α} :
    cornerBlockSucc c B = cornerBlockSucc c' B' ↔ c = c' ∧ B = B' := by
  refine ⟨fun h ↦ ⟨?_, Matrix.ext fun i j ↦ ?_⟩, fun h ↦ h.1 ▸ h.2 ▸ rfl⟩
  · simpa using congrFun (congrFun h 0) 0
  · simpa using congrFun (congrFun h i.succ) j.succ

/-- Removing the row and the column indexed by `0` from `diag(c, B)` leaves `B`. -/
@[simp]
theorem submatrix_succ_succ_cornerBlockSucc (c : α) (B : Matrix (Fin m) (Fin m) α) :
    (cornerBlockSucc c B).submatrix Fin.succ Fin.succ = B := by
  ext i j
  simp

end Zero

/-- Block-diagonal matrices `diag(c, B)` multiply blockwise. -/
@[simp]
theorem cornerBlockSucc_mul_cornerBlockSucc [NonUnitalNonAssocSemiring α] (c c' : α)
    (B B' : Matrix (Fin m) (Fin m) α) :
    cornerBlockSucc c B * cornerBlockSucc c' B' = cornerBlockSucc (c * c') (B * B') := by
  simp only [cornerBlockSucc_eq_fromBlocksFinSucc,
    fromBlocksFinSucc_zero_mul_fromBlocksFinSucc_zero]

/-- `diag(c, B)` acts on `(a, v)` blockwise, as `(c * a, B *ᵥ v)`. -/
@[simp]
theorem cornerBlockSucc_mulVec_cons [NonUnitalNonAssocSemiring α] (c a : α)
    (B : Matrix (Fin m) (Fin m) α) (v : Fin m → α) :
    cornerBlockSucc c B *ᵥ (Fin.cons a v : Fin (m + 1) → α) = Fin.cons (c * a) (B *ᵥ v) := by
  ext i
  cases i using Fin.cases <;>
    simp only [cornerBlockSucc_def, mulVec, of_apply, Fin.cons_zero, Fin.cons_succ] <;>
    simp only [← vecCons.eq_def, cons_dotProduct_cons, zero_dotProduct,
      add_zero, zero_mul, zero_add]

/-- The block-diagonal matrix `diag(1, 1)` is the identity matrix. -/
@[simp]
theorem cornerBlockSucc_one [Zero α] [One α] :
    cornerBlockSucc (1 : α) (1 : Matrix (Fin m) (Fin m) α) = 1 := by
  refine ext_fin_succ ?_ (fun j ↦ ?_) (fun i ↦ ?_) (fun i j ↦ ?_) <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- The conjugate transpose of `diag(c, B)` is `diag(star c, star B)`. -/
@[simp]
theorem star_cornerBlockSucc [AddMonoid α] [StarAddMonoid α] (c : α)
    (B : Matrix (Fin m) (Fin m) α) :
    star (cornerBlockSucc c B) = cornerBlockSucc (star c) (star B) := by
  refine ext_fin_succ ?_ (fun j ↦ ?_) (fun i ↦ ?_) (fun i j ↦ ?_) <;>
    simp [star_eq_conjTranspose, conjTranspose_apply]

/-- The block-diagonal matrix `diag(c, diag(d))` is the diagonal matrix with entries
`c, d₀, d₁, …`. -/
theorem cornerBlockSucc_diagonal [Zero α] (c : α) (d : Fin m → α) :
    cornerBlockSucc c (diagonal d) = diagonal (Fin.cons c d) := by
  refine ext_fin_succ ?_ (fun j ↦ ?_) (fun i ↦ ?_) (fun i j ↦ ?_) <;>
    simp [diagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- The block-diagonal matrix `diag(1, 1 + c Eᵢⱼ)` is the transvection `1 + c Eᵢ₊₁,ⱼ₊₁`. -/
@[simp]
theorem cornerBlockSucc_transvection [CommRing α] (i j : Fin m) (c : α) :
    cornerBlockSucc 1 (transvection i j c) = transvection i.succ j.succ c := by
  refine ext_fin_succ ?_ (fun b ↦ ?_) (fun a ↦ ?_) (fun a b ↦ ?_)
  · simp [transvection]
  · simp [transvection, one_apply_ne (Fin.succ_ne_zero b).symm]
  · simp [transvection, one_apply_ne (Fin.succ_ne_zero a)]
  · simp only [transvection, cornerBlockSucc_succ_succ, Matrix.add_apply, Matrix.single_apply,
      Matrix.one_apply, Fin.succ_inj]

/-- Over a commutative ring, the block-diagonal matrix `diag(c, B)` has determinant `c * det B`. -/
@[simp]
theorem det_cornerBlockSucc [CommRing α] (c : α) (B : Matrix (Fin m) (Fin m) α) :
    (cornerBlockSucc c B).det = c * B.det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  simp [submatrix_succ_succ_cornerBlockSucc]

end Matrix
