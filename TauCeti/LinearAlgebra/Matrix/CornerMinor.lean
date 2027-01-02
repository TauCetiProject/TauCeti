/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.Matrix.Determinant.SingleRow
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Parity
import TauCeti.LinearAlgebra.Matrix.Congruence

/-!
# The corner minor of a doubly singular matrix

The *corner minor* of a square matrix `A` indexed by `Fin (n + 1)` is the determinant of the
submatrix obtained by deleting its last row and its last column, that is, the determinant of
`A.submatrix Fin.castSucc Fin.castSucc`. Unlike the determinant it is not a conjugation
invariant in general. It becomes one on a matrix that is annihilated on the right by a column
vector `u` and on the left by a row vector `w`, as soon as the conjugating matrix fixes `u` and
`w` as well and the last coordinates of `u` and `w` are units: this is
`Matrix.det_submatrix_castSucc_conj`.

The mechanism is that `u` and `w` give `A` a factorisation through the corner minor's own index
type `Fin n`: the identity with its last row replaced by `w` carries `A` into the image of the
inclusion `Fin n ↪ Fin (n + 1)`, and the identity with its last column replaced by `u` does the
same on the other side. A conjugation `A ↦ N * A * N⁻¹` by a matrix fixing `u` and `w` therefore
multiplies the corner minor by `N.det` on one side and by `N.det⁻¹` on the other.

The rectangular deletion and inclusion matrices and the row and column framing matrices are
recorded first under `[Zero R] [One R]`, followed by their interaction with matrix
multiplication under `[NonAssocSemiring R]`. The sparse Laplace expansions along the last row
and column, the description of the corner minor as an ordinary determinant after replacing the
last column by the last standard basis vector, and the conjugation invariance formula are
proved under `[CommRing R]`.

The intended source of such a matrix is `burau b - 1` for a braid `b`, where `u` is the all-ones
vector and `w` is the geometric vector `(1, t, …, t ^ n)`.

## Main results

* `Matrix.det_eq_mul_det_submatrix_castSucc_of_row` and
  `Matrix.det_eq_mul_det_submatrix_castSucc_of_col`: the determinant of a matrix whose last row,
  or whose last column, vanishes off the diagonal is the corner entry times the corner minor.
* `Matrix.det_eq_mul_det_submatrix_sub_of_row` and
  `Matrix.det_eq_mul_det_submatrix_sub_of_col`: the two-term expansion of the determinant of a
  matrix whose last row, or whose last column, vanishes outside its last two entries.
* `Matrix.det_eq_det_submatrix_castSucc_of_apply_last`: the determinant of a matrix whose last
  row is that of the identity is its corner minor.
* `Matrix.det_updateCol_last_single`: replacing the last column by the last standard basis vector
  turns the determinant into the corner minor.
* `Matrix.det_eq_sub_sum_mul_det_submatrix_castSucc_of_col` and
  `Matrix.det_eq_sub_sum_mul_det_submatrix_castSucc_of_row`: bordered determinant formulas along
  the last column or last row when its off-corner entries are a linear combination of the corner
  block's columns or rows.
* `Matrix.det_succ_eq_mul_det_sub_dotProduct_adjugate_mulVec`: the general bordered determinant
  formula `d * det A - c ⬝ᵥ adj A *ᵥ b`, with no invertibility assumption.
* `Matrix.det_submatrix_snoc_snoc`: the same formula for a submatrix selected by tuples extended
  with `Fin.snoc`, expanded as a double sum over the adjugate.
* `Matrix.submatrix_mul_of_mulVec_single`: deleting the last row and column commutes with a
  product when the left factor fixes the last standard basis vector.
* `Matrix.det_updateCol_last_smul_col_sub_single_of_det_sub_one_eq_zero`: a determinant formula
  for replacing the last column of `M - 1` by a linear combination of the last columns of `M`
  and `1`.
* `Matrix.det_submatrix_castSucc_conj`: the corner minor of `N * A * N⁻¹` equals that of `A`,
  when `A` is annihilated by `u` on the right and by `w` on the left and `N` fixes both.
-/

public section

namespace Matrix

variable {n : ℕ} {R : Type*}

section ZeroOne

variable [Zero R] [One R]

/-! ### The two rectangular matrices that delete and restore the last coordinate -/

/-- The `n × (n + 1)` matrix that deletes the last coordinate. -/
private def projCastSucc (n : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin n) (Fin (n + 1)) R :=
  (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R).submatrix Fin.castSucc id

/-- The `(n + 1) × n` matrix that includes the first `n` coordinates. -/
private def inclCastSucc (n : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin (n + 1)) (Fin n) R :=
  (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R).submatrix id Fin.castSucc

private theorem projCastSucc_apply (a : Fin n) (b : Fin (n + 1)) :
    projCastSucc n R a b = if a.castSucc = b then 1 else 0 := by
  rw [projCastSucc, submatrix_apply, Matrix.one_apply]
  rfl

private theorem inclCastSucc_apply (a : Fin (n + 1)) (b : Fin n) :
    inclCastSucc n R a b = if a = b.castSucc then 1 else 0 := by
  rw [inclCastSucc, submatrix_apply, Matrix.one_apply]
  rfl

/-! ### The two square matrices built from the annihilating vectors -/

/-- The identity with its last row replaced by `w`. -/
private def rowFrame (w : Fin (n + 1) → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R).updateRow (Fin.last n) w

/-- The identity with its last column replaced by `u`. -/
private def colFrame (u : Fin (n + 1) → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R).updateCol (Fin.last n) u

private theorem rowFrame_castSucc (w : Fin (n + 1) → R) (a : Fin n) (b : Fin (n + 1)) :
    rowFrame w a.castSucc b = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) a.castSucc b := by
  rw [rowFrame, updateRow_ne (Fin.castSucc_lt_last a).ne]

private theorem colFrame_castSucc (u : Fin (n + 1) → R) (a : Fin (n + 1)) (b : Fin n) :
    colFrame u a b.castSucc = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) a b.castSucc := by
  rw [colFrame, updateCol_ne (Fin.castSucc_lt_last b).ne]

private theorem submatrix_rowFrame (w : Fin (n + 1) → R) :
    (rowFrame w).submatrix Fin.castSucc Fin.castSucc = 1 := by
  ext a b
  rw [submatrix_apply, rowFrame_castSucc]
  simp [Matrix.one_apply]

private theorem submatrix_colFrame (u : Fin (n + 1) → R) :
    (colFrame u).submatrix Fin.castSucc Fin.castSucc = 1 := by
  ext a b
  rw [submatrix_apply, colFrame_castSucc]
  simp [Matrix.one_apply]

end ZeroOne

section NonAssocSemiring

variable [NonAssocSemiring R]

/-- Deleting the last row and column of a product is the product of the deletions, provided the
left factor has the last standard basis vector as its last column. -/
theorem submatrix_mul_of_mulVec_single (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hX : X *ᵥ Pi.single (Fin.last n) 1 = Pi.single (Fin.last n) 1) :
    (X * Y).submatrix Fin.castSucc Fin.castSucc =
      X.submatrix Fin.castSucc Fin.castSucc * Y.submatrix Fin.castSucc Fin.castSucc := by
  have hcol : X.col (Fin.last n) = Pi.single (Fin.last n) 1 := by
    rw [← mulVec_single_one]
    exact hX
  have hentry : ∀ i : Fin (n + 1),
      X i (Fin.last n) = (Pi.single (Fin.last n) 1 : Fin (n + 1) → R) i :=
    fun i => congrFun hcol i
  ext u v
  rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, hentry,
    Pi.single_eq_of_ne (Fin.castSucc_lt_last u).ne, zero_mul, add_zero]
  rfl

private theorem projCastSucc_mul {m : Type*} (A : Matrix (Fin (n + 1)) m R) :
    projCastSucc n R * A = A.submatrix Fin.castSucc id := by
  have h := one_submatrix_mul Fin.castSucc (Equiv.refl (Fin (n + 1))) A
  simpa [projCastSucc] using h

private theorem mul_inclCastSucc {m : Type*} (A : Matrix m (Fin (n + 1)) R) :
    A * inclCastSucc n R = A.submatrix id Fin.castSucc := by
  have h := mul_submatrix_one (Equiv.refl (Fin (n + 1))) Fin.castSucc A
  simpa [inclCastSucc] using h

private theorem projCastSucc_mul_mul_inclCastSucc (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    projCastSucc n R * A * inclCastSucc n R = A.submatrix Fin.castSucc Fin.castSucc := by
  simpa only [projCastSucc, inclCastSucc] using
    submatrix_one_mul_mul_submatrix_one Fin.castSucc A

private theorem projCastSucc_mul_rowFrame (w : Fin (n + 1) → R) :
    projCastSucc n R * rowFrame w = projCastSucc n R := by
  rw [projCastSucc_mul]
  ext a b
  rw [submatrix_apply, rowFrame_castSucc]
  rfl

private theorem colFrame_mul_inclCastSucc (u : Fin (n + 1) → R) :
    colFrame u * inclCastSucc n R = inclCastSucc n R := by
  rw [mul_inclCastSucc]
  ext a b
  rw [submatrix_apply, colFrame_castSucc]
  rfl

private theorem rowFrame_mul (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) {w : Fin (n + 1) → R}
    (hw : w ᵥ* A = 0) :
    rowFrame w * A = inclCastSucc n R * (projCastSucc n R * A) := by
  rw [projCastSucc_mul]
  ext i k
  rcases eq_or_ne i (Fin.last n) with rfl | hi
  · have h1 : (rowFrame w * A) (Fin.last n) k = (w ᵥ* A) k := by
      simp [Matrix.mul_apply, vecMul, dotProduct, rowFrame, updateRow_self]
    have h2 : ∀ j : Fin n, inclCastSucc n R (Fin.last n) j = 0 := fun j => by
      rw [inclCastSucc_apply]
      simp [(Fin.castSucc_lt_last j).ne']
    rw [h1, hw, Pi.zero_apply, Matrix.mul_apply]
    simp [h2]
  · obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
    have h2 : ∀ j : Fin n, inclCastSucc n R i.castSucc j = if i = j then 1 else 0 := fun j => by
      rw [inclCastSucc_apply]
      simp [Fin.castSucc_inj]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [rowFrame_castSucc, h2, Matrix.one_apply, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, submatrix_apply, id]

private theorem mul_colFrame (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) {u : Fin (n + 1) → R}
    (hu : A *ᵥ u = 0) :
    A * colFrame u = A * inclCastSucc n R * projCastSucc n R := by
  rw [mul_inclCastSucc]
  ext i k
  rcases eq_or_ne k (Fin.last n) with rfl | hk
  · have h1 : (A * colFrame u) i (Fin.last n) = (A *ᵥ u) i := by
      simp [Matrix.mul_apply, mulVec, dotProduct, colFrame, updateCol_self]
    have h2 : ∀ j : Fin n, projCastSucc n R j (Fin.last n) = 0 := fun j => by
      rw [projCastSucc_apply]
      simp [(Fin.castSucc_lt_last j).ne]
    rw [h1, hu, Pi.zero_apply, Matrix.mul_apply]
    simp [h2]
  · obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last hk
    have h2 : ∀ j : Fin n, projCastSucc n R j k.castSucc = if j = k then 1 else 0 := fun j => by
      rw [projCastSucc_apply]
      simp [Fin.castSucc_inj]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [colFrame_castSucc, h2, Matrix.one_apply, mul_ite, mul_zero, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, submatrix_apply, id]

end NonAssocSemiring

variable [CommRing R]

/-- Laplace expansion along the last row of a matrix whose last row vanishes off the diagonal. -/
theorem det_eq_mul_det_submatrix_castSucc_of_row (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (h : ∀ j, j ≠ Fin.last n → A (Fin.last n) j = 0) :
    A.det = A (Fin.last n) (Fin.last n) * (A.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [det_eq_neg_one_pow_mul_elem_mul_det_submatrix_succAbove_of_row
    A (Fin.last n) (Fin.last n) h,
    Fin.succAbove_last, Fin.val_last, Even.neg_one_pow ⟨n, rfl⟩, one_mul]

/-- Laplace expansion along the last row of a matrix whose last row vanishes outside its last two
entries. -/
theorem det_eq_mul_det_submatrix_sub_of_row (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (h : ∀ j : Fin n, A (Fin.last (n + 1)) j.castSucc.castSucc = 0) :
    A.det = A (Fin.last (n + 1)) (Fin.last (n + 1)) * (A.submatrix Fin.castSucc Fin.castSucc).det -
      A (Fin.last (n + 1)) (Fin.last n).castSucc *
        (A.submatrix Fin.castSucc (Fin.last n).castSucc.succAbove).det := by
  rw [det_succ_row A (Fin.last (n + 1)), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Finset.sum_eq_zero fun j _ ↦ by rw [h j, mul_zero, zero_mul], Fin.succAbove_last, Fin.val_last,
    Fin.val_castSucc, Fin.val_last, Odd.neg_one_pow ⟨n, by ring⟩, Even.neg_one_pow ⟨n + 1, rfl⟩]
  ring

/-- Laplace expansion along the last column of a matrix whose last column vanishes off the
diagonal. -/
theorem det_eq_mul_det_submatrix_castSucc_of_col (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (h : ∀ i, i ≠ Fin.last n → A i (Fin.last n) = 0) :
    A.det = A (Fin.last n) (Fin.last n) * (A.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [← det_transpose A, det_eq_mul_det_submatrix_castSucc_of_row Aᵀ h,
    transpose_apply, ← transpose_submatrix, det_transpose]

/-- Laplace expansion along the last column of a matrix whose last column vanishes outside its last
two entries. -/
theorem det_eq_mul_det_submatrix_sub_of_col (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (h : ∀ i : Fin n, A i.castSucc.castSucc (Fin.last (n + 1)) = 0) :
    A.det = A (Fin.last (n + 1)) (Fin.last (n + 1)) * (A.submatrix Fin.castSucc Fin.castSucc).det -
      A (Fin.last n).castSucc (Fin.last (n + 1)) *
        (A.submatrix (Fin.last n).castSucc.succAbove Fin.castSucc).det := by
  rw [← det_transpose A, det_eq_mul_det_submatrix_sub_of_row Aᵀ h]
  simp only [transpose_apply, ← transpose_submatrix, det_transpose]

/-- The determinant of a matrix whose last row is that of the identity is its corner minor. -/
theorem det_eq_det_submatrix_castSucc_of_apply_last {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (h : A (Fin.last n) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n)) :
    A.det = (A.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [det_eq_mul_det_submatrix_castSucc_of_row A fun j hj ↦ by rw [h, one_apply_ne' hj], h,
    one_apply_eq, one_mul]

/-- Replacing the last column of a matrix by the last standard basis vector turns its determinant
into its corner minor. -/
theorem det_updateCol_last_single (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (A.updateCol (Fin.last n) (Pi.single (Fin.last n) 1)).det =
      (A.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [det_eq_mul_det_submatrix_castSucc_of_col _ fun i hi => by
      rw [updateCol_self, Pi.single_eq_of_ne hi],
    updateCol_self, Pi.single_eq_same, one_mul]
  congr 1
  ext a b
  rw [submatrix_apply, submatrix_apply,
    updateCol_ne (Fin.castSucc_lt_last b).ne]

/-- **Bordered determinant along the last column.** If the off-corner entries of the last column of
`M` are a linear combination `∑ j, M i.castSucc j.castSucc * w j` of the preceding columns, then
`M.det` is `(M (Fin.last n) (Fin.last n) - ∑ j, M (Fin.last n) j.castSucc * w j)` times the corner
minor, without assuming the corner minor is invertible. -/
theorem det_eq_sub_sum_mul_det_submatrix_castSucc_of_col
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) {w : Fin n → R}
    (hw : ∀ i : Fin n, M i.castSucc (Fin.last n) = ∑ j : Fin n, M i.castSucc j.castSucc * w j) :
    M.det = (M (Fin.last n) (Fin.last n) - ∑ j : Fin n, M (Fin.last n) j.castSucc * w j) *
      (M.submatrix Fin.castSucc Fin.castSucc).det := by
  set s := M (Fin.last n) (Fin.last n) - ∑ j : Fin n, M (Fin.last n) j.castSucc * w j
  let c : Fin (n + 1) → R := Fin.snoc w 0
  -- `c` is a `let` binding, so record its last coordinate explicitly for `rw`.
  have hc_last : c (Fin.last n) = 0 := Fin.snoc_last _ _
  have hcol : (fun u ↦ M u (Fin.last n)) =
      (fun u ↦ ∑ i : Fin (n + 1), c i • M u i) +
        s • (Pi.single (Fin.last n) 1 : Fin (n + 1) → R) := by
    funext u
    rw [Pi.add_apply, Fin.sum_univ_castSucc, hc_last, zero_smul, add_zero]
    rcases eq_or_ne u (Fin.last n) with rfl | hu
    · simp [s, c, mul_comm]
    · obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hu
      simp [hw i, c, mul_comm]
  conv_lhs => rw [← updateCol_eq_self M (Fin.last n), hcol]
  rw [det_updateCol_add, det_updateCol_sum, hc_last, zero_smul, zero_add, det_updateCol_smul,
    det_updateCol_last_single]

/-- **Bordered determinant along the last row.** If the off-corner entries of the last row of `M`
are a linear combination `∑ i, w i * M i.castSucc j.castSucc` of the preceding rows, then `M.det`
is `(M (Fin.last n) (Fin.last n) - ∑ i, w i * M i.castSucc (Fin.last n))` times the corner
minor. -/
theorem det_eq_sub_sum_mul_det_submatrix_castSucc_of_row
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) {w : Fin n → R}
    (hw : ∀ j : Fin n, M (Fin.last n) j.castSucc = ∑ i : Fin n, w i * M i.castSucc j.castSucc) :
    M.det = (M (Fin.last n) (Fin.last n) - ∑ i : Fin n, w i * M i.castSucc (Fin.last n)) *
      (M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [← det_transpose M, det_eq_sub_sum_mul_det_submatrix_castSucc_of_col Mᵀ
    (w := w) (fun j ↦ by simpa [mul_comm] using hw j), transpose_apply, ← transpose_submatrix,
    det_transpose]
  simp only [transpose_apply, mul_comm]

/-- **The bordered determinant formula.** A matrix indexed by `Fin (n + 1)` has determinant
`d * det A - c ⬝ᵥ adj A *ᵥ b`, where `A` is its leading `n × n` block, `b` and `c` are the rest of
its last column and last row, and `d` is its corner entry. Neither `A` nor `d` needs to be
invertible. -/
theorem det_succ_eq_mul_det_sub_dotProduct_adjugate_mulVec
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    M.det = M (Fin.last n) (Fin.last n) * (M.submatrix Fin.castSucc Fin.castSucc).det -
      (fun j ↦ M (Fin.last n) (Fin.castSucc j)) ⬝ᵥ
        ((M.submatrix Fin.castSucc Fin.castSucc).adjugate *ᵥ
          fun i ↦ M (Fin.castSucc i) (Fin.last n)) := by
  rcases n with _ | n
  · simp [det_unique, dotProduct]
  rw [det_succ_column M (Fin.last (n + 1)), Fin.sum_univ_castSucc]
  simp only [Fin.succAbove_last, Fin.val_last, ← two_mul, (even_two_mul _).neg_one_pow, one_mul,
    Fin.val_castSucc]
  rw [add_comm, sub_eq_add_neg, mul_comm (M (Fin.last (n + 1)) (Fin.last (n + 1)))]
  congr 1
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [det_succ_row _ (Fin.last n), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [adjugate_fin_succ_eq_det_submatrix]
  -- The `(i, j)` minor of the leading block is the matching minor of `M` with the last row and
  -- column removed, and its sign differs from the cofactor sign in `M` by one factor of `-1`.
  have hsub : (M.submatrix (Fin.castSucc i).succAbove Fin.castSucc).submatrix Fin.castSucc
      j.succAbove = (M.submatrix Fin.castSucc Fin.castSucc).submatrix i.succAbove j.succAbove := by
    ext r s
    simp only [submatrix_apply, Fin.castSucc_succAbove_castSucc]
  have hexp : (i : ℕ) + (n + 1) + (n + j) = j + i + 1 + 2 * n := by omega
  have hsign : (-1 : R) ^ ((i : ℕ) + (n + 1)) * (-1) ^ (n + (j : ℕ)) = -(-1) ^ ((j : ℕ) + i) := by
    rw [← pow_add, hexp, TauCeti.neg_one_pow_add_two_mul, pow_succ, mul_neg_one]
  simp only [submatrix_apply, Fin.succAbove_last, Fin.val_last,
    Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i), hsub]
  linear_combination (M (Fin.castSucc i) (Fin.last (n + 1)) *
    M (Fin.last (n + 1)) (Fin.castSucc j) *
    ((M.submatrix Fin.castSucc Fin.castSucc).submatrix i.succAbove j.succAbove).det) * hsign

/-- The bordered determinant formula for a square submatrix whose rows and columns are selected by
tuples extended with `Fin.snoc`: the corner entry `M y z` times the determinant `det A` of the
leading submatrix `A`, minus the double sum of the adjugate of `A` against the new row and
column. -/
theorem det_submatrix_snoc_snoc {α β : Type*} (M : Matrix α β R) {k : ℕ} (r : Fin k → α)
    (c : Fin k → β) (y : α) (z : β) :
    (M.submatrix (Fin.snoc r y : Fin (k + 1) → α) (Fin.snoc c z : Fin (k + 1) → β)).det =
      M y z * (M.submatrix r c).det -
        ∑ b, ∑ a, (M.submatrix r c).adjugate b a * (M (r a) z * M y (c b)) := by
  have hA : (M.submatrix (Fin.snoc r y : Fin (k + 1) → α)
      (Fin.snoc c z : Fin (k + 1) → β)).submatrix Fin.castSucc Fin.castSucc = M.submatrix r c := by
    ext a b
    simp only [submatrix_apply, Fin.snoc_castSucc]
  rw [det_succ_eq_mul_det_sub_dotProduct_adjugate_mulVec, hA]
  simp only [submatrix_apply, Fin.snoc_last, Fin.snoc_castSucc, dotProduct, mulVec,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- The determinant of a matrix `M - 1` whose last column has been replaced by
`c • M.col (last) - e (last)`, in terms of the corner minor of `M - 1`. -/
theorem det_updateCol_last_smul_col_sub_single_of_det_sub_one_eq_zero
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hdet : (M - 1).det = 0) (c : R) :
    ((M - 1).updateCol (Fin.last n)
        (fun u => c * M u (Fin.last n) - (Pi.single (Fin.last n) 1 : Fin (n + 1) → R) u)).det =
      (c - 1) * ((M - 1).submatrix Fin.castSucc Fin.castSucc).det := by
  have hfun : (fun u => c * M u (Fin.last n) - (Pi.single (Fin.last n) 1 : Fin (n + 1) → R) u) =
      c • (fun u => (M - 1) u (Fin.last n)) +
        (c - 1) • (Pi.single (Fin.last n) 1 : Fin (n + 1) → R) := by
    funext u
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.one_apply,
      Pi.single_apply]
    split_ifs <;> ring
  rw [hfun, det_updateCol_add, det_updateCol_smul, det_updateCol_smul,
    updateCol_eq_self, hdet, det_updateCol_last_single, mul_zero, zero_add]

private theorem det_rowFrame (w : Fin (n + 1) → R) : (rowFrame w).det = w (Fin.last n) := by
  rw [det_eq_mul_det_submatrix_castSucc_of_col _ ?_, submatrix_rowFrame, det_one, mul_one,
    rowFrame, updateRow_self]
  intro i hi
  rw [rowFrame, updateRow_ne hi, one_apply_ne hi]

private theorem det_colFrame (u : Fin (n + 1) → R) : (colFrame u).det = u (Fin.last n) := by
  rw [det_eq_mul_det_submatrix_castSucc_of_row _ ?_, submatrix_colFrame, det_one, mul_one,
    colFrame, updateCol_self]
  intro j hj
  rw [colFrame, updateCol_ne hj, one_apply_ne' hj]

/-! ### Conjugation invariance of the corner minor -/

private theorem det_projCastSucc_mul_mul (N : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    {w : Fin (n + 1) → R} (hwN : w ᵥ* N = w) (hw : IsUnit (w (Fin.last n))) :
    (projCastSucc n R * N * ((rowFrame w)⁻¹ * inclCastSucc n R)).det = N.det := by
  have hdet : IsUnit (rowFrame w).det := by rw [det_rowFrame]; exact hw
  have hmul : rowFrame w * (rowFrame w)⁻¹ = 1 := mul_nonsing_inv _ hdet
  have hlast : rowFrame w (Fin.last n) = w := updateRow_self
  have hrow : (rowFrame w * N * (rowFrame w)⁻¹) (Fin.last n) =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) := by
    have h1 : (rowFrame w * N) (Fin.last n) = rowFrame w (Fin.last n) := by
      rw [mul_apply_eq_vecMul, hlast, hwN]
    rw [mul_apply_eq_vecMul, h1, ← mul_apply_eq_vecMul, hmul]
  have hsub : (rowFrame w * N * (rowFrame w)⁻¹).submatrix Fin.castSucc Fin.castSucc =
      projCastSucc n R * N * ((rowFrame w)⁻¹ * inclCastSucc n R) := by
    rw [← projCastSucc_mul_mul_inclCastSucc]
    calc projCastSucc n R * (rowFrame w * N * (rowFrame w)⁻¹) * inclCastSucc n R
        = projCastSucc n R * rowFrame w * (N * ((rowFrame w)⁻¹ * inclCastSucc n R)) := by
          simp only [Matrix.mul_assoc]
      _ = projCastSucc n R * N * ((rowFrame w)⁻¹ * inclCastSucc n R) := by
          rw [projCastSucc_mul_rowFrame, Matrix.mul_assoc]
  have hone : (rowFrame w).det * ((rowFrame w)⁻¹).det = 1 := by
    rw [← det_mul, hmul, det_one]
  have hexp : (rowFrame w * N * (rowFrame w)⁻¹).det =
      (projCastSucc n R * N * ((rowFrame w)⁻¹ * inclCastSucc n R)).det := by
    rw [det_eq_mul_det_submatrix_castSucc_of_row _ fun j hj => by
      rw [congrFun hrow j, one_apply_ne' hj], hsub, congrFun hrow (Fin.last n),
      one_apply_eq, one_mul]
  rw [← hexp, det_mul, det_mul]
  linear_combination N.det * hone

private theorem det_mul_mul_inclCastSucc (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    {u : Fin (n + 1) → R} (hMu : M *ᵥ u = u) (hu : IsUnit (u (Fin.last n))) :
    (projCastSucc n R * (colFrame u)⁻¹ * M * inclCastSucc n R).det = M.det := by
  have hdet : IsUnit (colFrame u).det := by rw [det_colFrame]; exact hu
  have hmul : (colFrame u)⁻¹ * colFrame u = 1 := nonsing_inv_mul _ hdet
  have hUe : colFrame u *ᵥ Pi.single (Fin.last n) 1 = u := by
    rw [mulVec_single_one]
    funext i
    rw [col_apply, colFrame, updateCol_self]
  have hUinv : (colFrame u)⁻¹ *ᵥ u = Pi.single (Fin.last n) 1 := by
    have h : (colFrame u)⁻¹ *ᵥ (colFrame u *ᵥ Pi.single (Fin.last n) 1) =
        Pi.single (Fin.last n) 1 := by
      rw [mulVec_mulVec, hmul, one_mulVec]
    rwa [hUe] at h
  have key : ∀ i, ((colFrame u)⁻¹ * M * colFrame u) i (Fin.last n) =
      (Pi.single (Fin.last n) 1 : Fin (n + 1) → R) i := by
    have hkey : ((colFrame u)⁻¹ * M * colFrame u) *ᵥ Pi.single (Fin.last n) 1 =
        Pi.single (Fin.last n) 1 := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hUe, hMu, hUinv]
    intro i
    have h := congrFun hkey i
    rwa [mulVec_single_one, col_apply] at h
  have hsub : ((colFrame u)⁻¹ * M * colFrame u).submatrix Fin.castSucc Fin.castSucc =
      projCastSucc n R * (colFrame u)⁻¹ * M * inclCastSucc n R := by
    rw [← projCastSucc_mul_mul_inclCastSucc]
    calc projCastSucc n R * ((colFrame u)⁻¹ * M * colFrame u) * inclCastSucc n R
        = projCastSucc n R * (colFrame u)⁻¹ * M * (colFrame u * inclCastSucc n R) := by
          simp only [Matrix.mul_assoc]
      _ = projCastSucc n R * (colFrame u)⁻¹ * M * inclCastSucc n R := by
          rw [colFrame_mul_inclCastSucc]
  have hone : ((colFrame u)⁻¹).det * (colFrame u).det = 1 := by
    rw [← det_mul, hmul, det_one]
  have hexp : ((colFrame u)⁻¹ * M * colFrame u).det =
      (projCastSucc n R * (colFrame u)⁻¹ * M * inclCastSucc n R).det := by
    rw [det_eq_mul_det_submatrix_castSucc_of_col _ fun i hi => by
      rw [key i, Pi.single_eq_of_ne hi], hsub, key (Fin.last n), Pi.single_eq_same, one_mul]
  rw [← hexp, det_mul, det_mul]
  linear_combination M.det * hone

/-- **The corner minor is a conjugation invariant on doubly singular matrices.** If a square
matrix `A` is annihilated on the right by a column vector `u` and on the left by a row vector `w`,
both of which have a unit in their last coordinate, then conjugating `A` by any invertible matrix
that fixes `u` and `w` leaves the determinant of `A.submatrix Fin.castSucc Fin.castSucc`
unchanged. -/
theorem det_submatrix_castSucc_conj (A N : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    {u w : Fin (n + 1) → R} (hAu : A *ᵥ u = 0) (hwA : w ᵥ* A = 0) (hNu : N *ᵥ u = u)
    (hwN : w ᵥ* N = w) (hN : IsUnit N.det) (hu : IsUnit (u (Fin.last n)))
    (hw : IsUnit (w (Fin.last n))) :
    ((N * A * N⁻¹).submatrix Fin.castSucc Fin.castSucc).det =
      (A.submatrix Fin.castSucc Fin.castSucc).det := by
  have hNinv : N * N⁻¹ = 1 := mul_nonsing_inv _ hN
  have hNinv' : N⁻¹ * N = 1 := nonsing_inv_mul _ hN
  have hNinvu : N⁻¹ *ᵥ u = u := by
    conv_lhs => rw [← hNu]
    rw [mulVec_mulVec, hNinv', one_mulVec]
  have hrowdet : IsUnit (rowFrame w).det := by rw [det_rowFrame]; exact hw
  have hcoldet : IsUnit (colFrame u).det := by rw [det_colFrame]; exact hu
  have hGinv : (rowFrame w)⁻¹ * rowFrame w = 1 := nonsing_inv_mul _ hrowdet
  have hUinv : colFrame u * (colFrame u)⁻¹ = 1 := mul_nonsing_inv _ hcoldet
  -- the canonical factorisation of `A` through the corner index type
  have hA1 : (rowFrame w)⁻¹ * inclCastSucc n R * (projCastSucc n R * A) = A := by
    calc (rowFrame w)⁻¹ * inclCastSucc n R * (projCastSucc n R * A)
        = (rowFrame w)⁻¹ * (inclCastSucc n R * (projCastSucc n R * A)) := by
          rw [Matrix.mul_assoc]
      _ = A := by rw [← rowFrame_mul A hwA, ← Matrix.mul_assoc, hGinv, one_mul]
  have hA2 : A * inclCastSucc n R * (projCastSucc n R * (colFrame u)⁻¹) = A := by
    calc A * inclCastSucc n R * (projCastSucc n R * (colFrame u)⁻¹)
        = A * inclCastSucc n R * projCastSucc n R * (colFrame u)⁻¹ :=
          (Matrix.mul_assoc _ _ _).symm
      _ = A := by rw [← mul_colFrame A hAu, Matrix.mul_assoc, hUinv, mul_one]
  have hPA : projCastSucc n R * A =
      A.submatrix Fin.castSucc Fin.castSucc * (projCastSucc n R * (colFrame u)⁻¹) := by
    calc projCastSucc n R * A
        = projCastSucc n R * (A * inclCastSucc n R * (projCastSucc n R * (colFrame u)⁻¹)) := by
          rw [hA2]
      _ = projCastSucc n R * A * inclCastSucc n R * (projCastSucc n R * (colFrame u)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [projCastSucc_mul_mul_inclCastSucc]
  have main : (N * A * N⁻¹).submatrix Fin.castSucc Fin.castSucc =
      projCastSucc n R * N * ((rowFrame w)⁻¹ * inclCastSucc n R) *
        (A.submatrix Fin.castSucc Fin.castSucc) *
        (projCastSucc n R * (colFrame u)⁻¹ * N⁻¹ * inclCastSucc n R) := by
    rw [← projCastSucc_mul_mul_inclCastSucc]
    conv_lhs => rw [← hA1]
    rw [hPA]
    simp only [Matrix.mul_assoc]
  rw [main, det_mul, det_mul,
    det_projCastSucc_mul_mul N hwN hw, det_mul_mul_inclCastSucc N⁻¹ hNinvu hu]
  have hone : N.det * (N⁻¹).det = 1 := by rw [← det_mul, hNinv, det_one]
  linear_combination (A.submatrix Fin.castSucc Fin.castSucc).det * hone

end Matrix
