/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hessenberg.Basic

/-!
# Upper bidiagonal matrices

A rectangular matrix `B` is *upper bidiagonal* when its nonzero entries lie on the diagonal and
the first superdiagonal. This is the form to which Golub–Kahan bidiagonalization reduces a matrix
by unitary transformations `Pᴴ A Q` on both sides, as the first stage of the computation of its
singular values.

For an `m × n` upper bidiagonal matrix `B` with `n ≤ m`, the rows from `n` on vanish, so `B` is
the square upper bidiagonal block of its first `n` rows stacked on a zero block. The product
`Bᴴ C` of two upper bidiagonal matrices is tridiagonal; in particular so is the Gram matrix
`Bᴴ B`.

## Main definitions

* `Matrix.IsUpperBidiagonal B`: the entry `B i j` vanishes unless `j = i` or `j = i + 1`.

## Main results

* `Matrix.isUpperBidiagonal_iff`: the entries below the diagonal and above the first
  superdiagonal vanish.
* `Matrix.IsUpperBidiagonal.submatrix_castLE`: the block of the first `k` rows of an upper
  bidiagonal matrix is upper bidiagonal.
* `Matrix.IsUpperBidiagonal.isTridiagonal_conjTranspose_mul`: `Bᴴ * C` is tridiagonal for upper
  bidiagonal `B` and `C`.

## References

* J. Stoer, R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002, §6.7,
  pp. 436–437.
* L. N. Trefethen, D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Lecture 31, p. 236.
-/

public section

namespace Matrix

variable {R : Type*} {m n : ℕ}

/-- The rectangular matrix `B` is *upper bidiagonal*: its nonzero entries lie on the diagonal and
the first superdiagonal. For `n ≤ m` an `m × n` upper bidiagonal matrix is a square upper
bidiagonal block stacked on a zero block. -/
def IsUpperBidiagonal [Zero R] (B : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ i j, B i j ≠ 0 → j.val = i.val ∨ j.val = i.val + 1

/-- Upper bidiagonality in terms of the positions of nonzero entries. -/
theorem isUpperBidiagonal_def [Zero R] {B : Matrix (Fin m) (Fin n) R} :
    B.IsUpperBidiagonal ↔ ∀ i j, B i j ≠ 0 → j.val = i.val ∨ j.val = i.val + 1 :=
  Iff.rfl

/-- A matrix is upper bidiagonal if and only if its entries below the diagonal and above the first
superdiagonal vanish. -/
theorem isUpperBidiagonal_iff [Zero R] {B : Matrix (Fin m) (Fin n) R} :
    B.IsUpperBidiagonal ↔
      (∀ (i : Fin m) (j : Fin n), (j : ℕ) < i → B i j = 0) ∧
        ∀ (i : Fin m) (j : Fin n), (i : ℕ) + 1 < j → B i j = 0 := by
  refine ⟨fun h ↦ ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩, fun h i j hB ↦ ?_⟩
  · by_contra hB
    have := h i j hB
    omega
  · by_contra hB
    have := h i j hB
    omega
  · by_contra hij
    exact hB (if hji : (j : ℕ) < i then h.1 i j hji else h.2 i j (by omega))

namespace IsUpperBidiagonal

variable [Zero R] {B : Matrix (Fin m) (Fin n) R}

/-- A nonzero entry of an upper bidiagonal matrix lies on the diagonal or first superdiagonal. -/
theorem val_eq_or_eq_add_one_of_ne_zero (hB : B.IsUpperBidiagonal) {i : Fin m} {j : Fin n}
    (hij : B i j ≠ 0) : j.val = i.val ∨ j.val = i.val + 1 :=
  hB i j hij

/-- The entries of an upper bidiagonal matrix below the diagonal vanish. -/
theorem apply_eq_zero_of_lt (hB : B.IsUpperBidiagonal) {i : Fin m} {j : Fin n}
    (hij : (j : ℕ) < i) : B i j = 0 :=
  (isUpperBidiagonal_iff.1 hB).1 i j hij

/-- The entries of an upper bidiagonal matrix above the first superdiagonal vanish. -/
theorem apply_eq_zero_of_add_one_lt (hB : B.IsUpperBidiagonal) {i : Fin m} {j : Fin n}
    (hij : (i : ℕ) + 1 < j) : B i j = 0 :=
  (isUpperBidiagonal_iff.1 hB).2 i j hij

/-- Restricting an upper bidiagonal matrix to its first `k` rows keeps it upper bidiagonal. For
`k = n ≤ m` this is the square top block of an `m × n` upper bidiagonal matrix. -/
theorem submatrix_castLE (hB : B.IsUpperBidiagonal) {k : ℕ} (h : k ≤ m) :
    (B.submatrix (Fin.castLE h) id).IsUpperBidiagonal :=
  fun i j hij ↦ hB (Fin.castLE h i) j hij

end IsUpperBidiagonal

/-- If `B` and `C` are upper bidiagonal `m × n` matrices, then `Bᴴ * C` is tridiagonal: its entry
`(i, j)` is a sum of terms `star (B k i) * C k j` with `i, j ∈ {k, k + 1}`. In particular the Gram
matrix `Bᴴ * B` of an upper bidiagonal matrix is tridiagonal. -/
theorem IsUpperBidiagonal.isTridiagonal_conjTranspose_mul [NonUnitalNonAssocSemiring R]
    [StarAddMonoid R] {B C : Matrix (Fin m) (Fin n) R} (hB : B.IsUpperBidiagonal)
    (hC : C.IsUpperBidiagonal) : (Bᴴ * C).IsTridiagonal := by
  have key (i j : Fin n) (hij : ¬((i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1)) : (Bᴴ * C) i j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [conjTranspose_apply]
    by_cases hb : B k i = 0
    · rw [hb, star_zero, zero_mul]
    by_cases hc : C k j = 0
    · rw [hc, mul_zero]
    have := hB k i hb
    have := hC k j hc
    omega
  exact isTridiagonal_fin_iff.2 ⟨fun i j hij ↦ key i j (by omega), fun i j hij ↦ key i j (by omega)⟩

end Matrix
