/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.RowCol

/-!
# Columns of matrices

`Matrix.updateCol_mul_updateCol_apply_self` computes the replaced column of a product of matrices
with the same column replaced, when the new column of the right factor is `1` at that index and
supported on a set of rows together with it. `Matrix.eq_transpose_of_fin_one` writes a matrix with
one column as the transpose of the row matrix of that column.
`Matrix.mul_replicateCol_col_zero_eq_zero_iff` identifies vanishing of
`M * replicateCol Unit (v.col 0)` with `M * v = 0` for a one-column matrix `v`.
-/

public section

namespace Matrix

/-- Replacing column `i` of `P` by `v` makes the `i`-th diagonal entry of the
congruence of `b` equal to the value of its form at `v`. -/
@[simp]
theorem conjTranspose_mul_mul_updateCol_apply_self {m n R : Type*} [Fintype m]
    [DecidableEq n] [NonUnitalSemiring R] [Star R]
    (P : Matrix m n R) (b : Matrix m m R) (i : n) (v : m → R) :
    ((updateCol P i v)ᴴ * b * updateCol P i v) i i = star v ⬝ᵥ b *ᵥ v := by
  rw [mul_mul_apply, ← updateRow_conjTranspose, updateRow_self,
    ← updateRow_transpose, updateRow_self]

/-- The column `a` of a product of matrices with replaced columns `a`, when the new column `y` of
the right factor is `1` at `a` and supported on `S ∪ {a}`. -/
theorem updateCol_mul_updateCol_apply_self {l p T : Type*} [NonAssocSemiring T] [Fintype p]
    [DecidableEq p] {J : Matrix l p T} {H : Matrix p p T} (a : p) (x : l → T) (y : p → T)
    (S : Finset p) (haS : a ∉ S) (hya : y a = 1) (hy : ∀ k, k ∉ S → k ≠ a → y k = 0) (i : l) :
    (J.updateCol a x * H.updateCol a y) i a = x i + ∑ k ∈ S, J i k * y k := by
  simp only [Matrix.mul_apply, updateCol_self, updateCol_apply]
  have hterm (k : p) : (if k = a then x i else J i k) * y k =
      (if k = a then x i else 0) + if k ∈ S then J i k * y k else 0 := by
    by_cases hka : k = a
    · subst hka
      simp [hya, haS]
    · by_cases hk : k ∈ S
      · simp [hka, hk]
      · simp [hka, hk, hy k hk hka]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp

/-- A matrix with one column is the transpose of the row matrix of its column `0`. -/
theorem eq_transpose_of_fin_one {m R : Type*} (A : Matrix m (Fin 1) R) :
    A = (of ![fun r => A r 0])ᵀ := by
  ext r c
  fin_cases c
  rfl

/-- Multiplying `M` by `replicateCol Unit (v.col 0)` vanishes if and only if `M * v = 0`. -/
theorem mul_replicateCol_col_zero_eq_zero_iff {m n R : Type*} [Fintype n]
    [NonUnitalNonAssocSemiring R] {M : Matrix m n R} {v : Matrix n (Fin 1) R} :
    M * replicateCol Unit (v.col 0) = 0 ↔ M * v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i b; obtain rfl : b = 0 := Fin.fin_one_eq_zero b
    simpa [Matrix.mul_apply, replicateCol] using congrFun₂ h i ()
  · ext i _; simpa [Matrix.mul_apply, replicateCol] using congrFun₂ h i 0

end Matrix
