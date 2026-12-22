/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg

import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.DesnanotJacobi
import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.Basic

/-!
# Alternation of the partial Laplace sums of a totally nonnegative matrix

Expanding the determinant of a square matrix `A` along its row `i` writes `det A` as the sum
`∑ k, A i k * adjugate A k i`. For a totally nonnegative matrix the partial sums of this expansion
alternate about their final value: with `P l = ∑ k < l, A i k * adjugate A k i`,

`0 ≤ (-1) ^ (i + 1 + l) * (P l - [i < l] det A)` for every `l`.

For the first row (`i = 0`) this says that the partial sums with an odd number of terms are
at least `det A` and those with an even number of terms are at most `det A` (Gantmacher–Krein);
Fallat and Vishwakarma proved it for every row.

## Main results

* `Matrix.IsTotallyNonneg.neg_one_pow_mul_sum_mul_adjugate_sub_nonneg`: the alternation of the
  partial Laplace sums along any row of a totally nonnegative matrix.

## Implementation notes

The partial sum `P l` is the determinant of `A` with the entries of row `i` in the columns `≥ l`
replaced by `0`. Reversing the order of both rows and columns preserves total nonnegativity and
turns `det A - P l` into the partial sum with `n - l` terms along row `n - 1 - i`; so it suffices
to show `0 ≤ (-1) ^ (i + 1 + l) * P l` for `l ≤ i`. This is proved by induction on the order of
`A`. If some minor of `A` without row `i` and a column `k₁ < l` is positive, expanding it along the
last column gives a row `i₀ ≠ i` such that the minor of `A` without the rows `i, i₀` and the columns
`k₁`, `n - 1` is positive. The Desnanot–Jacobi identity for the truncated matrix, with these rows
and columns, expresses `P l` times that minor through the minors of `A` without row `i` and partial
sums of the same kind for two submatrices of order `n - 1`, to which the induction hypothesis
applies.

## References

* F. R. Gantmacher and M. G. Krein, *Oscillation Matrices and Kernels and Small Vibrations of
  Mechanical Systems*, 1950; revised English edition, AMS Chelsea, 2002.
* S. M. Fallat and P. K. Vishwakarma, *Inequalities for totally nonnegative matrices:
  Gantmacher–Krein, Karlin, and Laplace*, Linear Algebra Appl. **694** (2024), 360–413,
  Theorem A.
-/

public section

open Finset

namespace Matrix

variable {R : Type*} [CommRing R]


/-- The matrix `A` with the entries of row `i` in the columns `k` with `l ≤ k` replaced by `0`. -/
private def truncRow {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i : Fin n) (l : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  A.updateRow i fun k ↦ if (k : ℕ) < l then A i k else 0

private theorem det_truncRow {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i : Fin n) (l : ℕ) :
    (truncRow A i l).det =
      ∑ k ∈ univ.filter fun k : Fin n ↦ (k : ℕ) < l, A i k * adjugate A k i := by
  rw [truncRow, det_updateRow_eq_dotProduct_adjugate, dotProduct, sum_filter]
  exact sum_congr rfl fun k _ ↦ by split_ifs <;> simp [mul_comm]

private theorem det_truncRow_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    (truncRow A i 0).det = 0 :=
  det_eq_zero_of_row_eq_zero i fun k ↦ by simp [truncRow]

private theorem truncRow_of_le {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i : Fin n) {l : ℕ}
    (hl : n ≤ l) : truncRow A i l = A := by
  rw [truncRow]
  convert updateRow_eq_self A i using 2
  ext k
  simp [show (k : ℕ) < l by omega]

/-- Reversing the order of the rows and the columns exchanges the partial sums of the row
expansion with the complementary ones. -/
private theorem det_sub_det_truncRow {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i : Fin n)
    (l : ℕ) :
    A.det - (truncRow A i l).det =
      (truncRow (A.submatrix Fin.rev Fin.rev) i.rev (n - l)).det := by
  have hsplit : A.det = (truncRow A i l).det +
      (A.updateRow i fun k ↦ if l ≤ (k : ℕ) then A i k else 0).det := by
    rw [truncRow, ← det_updateRow_add]
    congr 1
    convert (updateRow_eq_self A i).symm using 2
    ext k
    by_cases hk : (k : ℕ) < l <;> simp [hk, not_le.mpr, le_of_not_gt]
  rw [hsplit, add_sub_cancel_left, ← det_submatrix_equiv_self Fin.revPerm]
  congr 1
  ext a b
  by_cases ha : a = i.rev
  · subst ha
    simp only [submatrix_apply, Fin.revPerm_apply, Fin.rev_rev, updateRow_self, truncRow]
    congr 1
    simp only [Fin.val_rev]
    exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  · have ha' : a.rev ≠ i := fun h ↦ ha (by rw [← h, Fin.rev_rev])
    simp [truncRow, updateRow_ne ha, updateRow_ne ha']

/-- Deleting a row other than `i` and a column `k` from the truncated matrix gives a truncated
matrix of the submatrix. -/
private theorem submatrix_truncRow {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (i : Fin (n + 2)) (r : Fin (n + 1)) (k : Fin (n + 2)) {l l' : ℕ}
    (h : ∀ c : Fin (n + 1), (k.succAbove c : ℕ) < l ↔ (c : ℕ) < l') :
    (truncRow A i l).submatrix (i.succAbove r).succAbove k.succAbove =
      truncRow (A.submatrix (i.succAbove r).succAbove k.succAbove) (r.predAbove i) l' := by
  ext a c
  have hi := Fin.succAbove_succAbove_predAbove i r
  by_cases ha : a = r.predAbove i
  · subst ha
    simp [truncRow, hi, h c]
  · have ha' : (i.succAbove r).succAbove a ≠ i :=
      fun h' ↦ ha (Fin.succAbove_right_injective (h'.trans hi.symm))
    simp [truncRow, updateRow_ne ha, updateRow_ne ha']

/-- If every minor of `A` without row `i` and a column `k < l` vanishes, so does the partial sum
with `l` terms along row `i`. -/
private theorem det_truncRow_eq_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i : Fin (n + 1)) {l : ℕ}
    (h : ∀ k : Fin (n + 1), (k : ℕ) < l → (A.submatrix i.succAbove k.succAbove).det = 0) :
    (truncRow A i l).det = 0 := by
  rw [det_succ_row _ i]
  refine sum_eq_zero fun k _ ↦ ?_
  by_cases hk : (k : ℕ) < l
  · simp [truncRow, h k hk]
  · simp [truncRow, hk]

/-- The Desnanot–Jacobi identity for the truncated matrix `truncRow A i (m + 1)`, with the rows
`i, i.succAbove r` and the columns `k < m + 1` and `n + 1`. The minors without row `i` are those of
`A`, and the minors without row `i.succAbove r` are partial sums for submatrices of order
`n + 1`, along their row `r.predAbove i`. -/
private theorem det_truncRow_mul_det_submatrix {n m : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (i : Fin (n + 2)) (r : Fin (n + 1)) {k : Fin (n + 2)} (hk : k < Fin.last (n + 1))
    (hkm : (k : ℕ) < m + 1) :
    (truncRow A i (m + 1)).det * (A.submatrix (i.succAbove ∘ r.succAbove)
        ((Fin.last (n + 1)).succAbove ∘ (k.castPred (Fin.ne_last_of_lt hk)).succAbove)).det =
      (if r.castSucc < i then -1 else 1) *
        ((A.submatrix i.succAbove k.succAbove).det *
            (truncRow (A.submatrix (i.succAbove r).succAbove (Fin.last (n + 1)).succAbove)
              (r.predAbove i) (m + 1)).det -
          (A.submatrix i.succAbove (Fin.last (n + 1)).succAbove).det *
            (truncRow (A.submatrix (i.succAbove r).succAbove k.succAbove)
              (r.predAbove i) m).det) := by
  have hDJ := det_mul_det_submatrix_succAbove_comp_eq (truncRow A i (m + 1)) i r hk
  have hrows (f : Fin n → Fin (n + 1)) (g : Fin n → Fin (n + 2)) :
      (truncRow A i (m + 1)).submatrix (i.succAbove ∘ f) g = A.submatrix (i.succAbove ∘ f) g := by
    ext a b
    simp [truncRow]
  have hrow (k : Fin (n + 2)) : (truncRow A i (m + 1)).submatrix i.succAbove k.succAbove =
      A.submatrix i.succAbove k.succAbove := by
    simp [truncRow]
  have hX := submatrix_truncRow A i r (Fin.last (n + 1)) (l := m + 1) (l' := m + 1) fun c ↦ by
    simp only [Fin.succAbove_last, Fin.val_castSucc]
  have hY := submatrix_truncRow A i r k (l := m + 1) (l' := m) fun c ↦ by
    rcases lt_or_ge c.castSucc k with hc | hc
    · rw [Fin.succAbove_of_castSucc_lt _ _ hc, Fin.val_castSucc]
      rw [Fin.lt_def, Fin.val_castSucc] at hc
      omega
    · rw [Fin.succAbove_of_le_castSucc _ _ hc, Fin.val_succ]
      omega
  rwa [hrows, hrow, hrow, hX, hY] at hDJ

section Order

variable [LinearOrder R]

/-- If the minor of a totally nonnegative matrix `A` without row `i` and column `k < n + 1` is
nonzero, then for some row `i.succAbove r` the minor without the rows `i, i.succAbove r` and the
columns `k, n + 1` is positive: expand the first minor along its last column. -/
private theorem exists_det_submatrix_succAbove_comp_pos {n : ℕ}
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) R} (hA : A.IsTotallyNonneg) (i : Fin (n + 2))
    {k : Fin (n + 2)} (hk : k < Fin.last (n + 1))
    (hΔ : (A.submatrix i.succAbove k.succAbove).det ≠ 0) :
    ∃ r : Fin (n + 1), 0 < (A.submatrix (i.succAbove ∘ r.succAbove)
      ((Fin.last (n + 1)).succAbove ∘ (k.castPred (Fin.ne_last_of_lt hk)).succAbove)).det := by
  have hle : k ≤ (Fin.last n).castSucc := Fin.le_castSucc_iff.mpr (by rwa [Fin.succ_last])
  have hcols : k.succAbove ∘ (Fin.last n).succAbove =
      (Fin.last (n + 1)).succAbove ∘ (k.castPred (Fin.ne_last_of_lt hk)).succAbove := by
    funext c
    have h₁ := Fin.succAbove_succAbove_succAbove_predAbove k (Fin.last n) c
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succ_last,
      Fin.predAbove_of_le_castSucc _ _ hle] at h₁
    exact h₁.symm
  obtain ⟨r, hr⟩ : ∃ r : Fin (n + 1), (A.submatrix (i.succAbove ∘ r.succAbove)
      ((Fin.last (n + 1)).succAbove ∘ (k.castPred (Fin.ne_last_of_lt hk)).succAbove)).det ≠ 0 := by
    by_contra! h
    refine hΔ ?_
    rw [det_succ_column _ (Fin.last n)]
    refine sum_eq_zero fun r _ ↦ ?_
    rw [submatrix_submatrix, hcols, h r, mul_zero]
  exact ⟨r, lt_of_le_of_ne' (hA ((Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _))
    ((Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _))) hr⟩

variable [IsStrictOrderedRing R]

/-- The sign bookkeeping of the inductive step: from `P * D = ε * (Δ₁ * X - Δ₀ * Y)` with `D > 0`,
`Δ₁, Δ₀ ≥ 0`, `s ε X ≥ 0` and `s ε Y ≤ 0`, deduce `s P ≥ 0`. -/
private theorem nonneg_mul_of_mul_eq {s ε P D Δ₁ Δ₀ X Y : R} (hD : 0 < D) (hΔ₁ : 0 ≤ Δ₁)
    (hΔ₀ : 0 ≤ Δ₀) (h : P * D = ε * (Δ₁ * X - Δ₀ * Y)) (hX : 0 ≤ s * ε * X)
    (hY : 0 ≤ -(s * ε) * Y) : 0 ≤ s * P := by
  refine nonneg_of_mul_nonneg_left ?_ hD
  rw [show s * P * D = Δ₁ * (s * ε * X) + Δ₀ * (-(s * ε) * Y) by rw [mul_assoc, h]; ring]
  exact add_nonneg (mul_nonneg hΔ₁ hX) (mul_nonneg hΔ₀ hY)

/-- The inductive step: the sign of a partial sum with `l ≤ i` terms along row `i`, for a matrix of
order `n + 2`, assuming the alternation in order `n + 1`. -/
private theorem neg_one_pow_mul_det_truncRow_nonneg {n : ℕ}
    (ih : ∀ B : Matrix (Fin (n + 1)) (Fin (n + 1)) R, B.IsTotallyNonneg →
      ∀ (i : Fin (n + 1)) (l : ℕ),
        0 ≤ (-1) ^ ((i : ℕ) + 1 + l) * ((truncRow B i l).det - if (i : ℕ) < l then B.det else 0))
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) R} (hA : A.IsTotallyNonneg) (i : Fin (n + 2))
    {l : ℕ} (hl : l ≤ i) :
    0 ≤ (-1) ^ ((i : ℕ) + 1 + l) * (truncRow A i l).det := by
  obtain _ | m := l
  · simp [det_truncRow_zero]
  by_cases hz : ∀ k : Fin (n + 2), (k : ℕ) < m + 1 → (A.submatrix i.succAbove k.succAbove).det = 0
  · simp [det_truncRow_eq_zero A i hz]
  push Not at hz
  obtain ⟨k, hkm, hk⟩ := hz
  have hklast : k < Fin.last (n + 1) := by
    rw [Fin.lt_def, Fin.val_last]
    have := i.isLt
    omega
  obtain ⟨r, hD⟩ := exists_det_submatrix_succAbove_comp_pos hA i hklast hk
  have hΔ (k : Fin (n + 2)) : 0 ≤ (A.submatrix i.succAbove k.succAbove).det :=
    hA (Fin.strictMono_succAbove _) (Fin.strictMono_succAbove _)
  have hA₀ := hA.submatrix (Fin.strictMono_succAbove (i.succAbove r))
    (Fin.strictMono_succAbove (Fin.last (n + 1)))
  have hX := ih _ hA₀ (r.predAbove i) (m + 1)
  have hY := ih _ (hA.submatrix (Fin.strictMono_succAbove (i.succAbove r))
    (Fin.strictMono_succAbove k)) (r.predAbove i) m
  have h := det_truncRow_mul_det_submatrix A i r hklast hkm
  by_cases hri : r.castSucc < i
  · -- `i.succAbove r` precedes `i`, so `i` becomes row `i - 1` of the submatrices.
    have hi' : ((r.predAbove i : Fin (n + 1)) : ℕ) = (i : ℕ) - 1 := by
      rw [Fin.predAbove_of_castSucc_lt _ _ hri, Fin.val_pred]
    rw [hi'] at hX hY
    rw [ite_eq_left hri] at h
    refine nonneg_mul_of_mul_eq hD (hΔ k) (hΔ _) h ?_ ?_
    · split_ifs at hX with hlt
      · -- Here `l = i`: the sign is `+` and the partial sum is at least the determinant.
        rw [Even.neg_one_pow (n := (i : ℕ) - 1 + 1 + (m + 1)) ⟨m + 1, by omega⟩, one_mul] at hX
        rw [Odd.neg_one_pow (n := (i : ℕ) + 1 + (m + 1)) ⟨m + 1, by omega⟩]
        linarith [hA₀.det_nonneg]
      · rwa [sub_zero, neg_one_pow_congr (n := (i : ℕ) + 1 + (m + 1) + 1)
          (by simp only [Nat.even_iff]; omega), pow_succ] at hX
    · rw [mul_neg_one, neg_neg]
      rwa [ite_eq_right (show ¬((i : ℕ) - 1 < m) by omega), sub_zero,
        neg_one_pow_congr (n := (i : ℕ) + 1 + (m + 1)) (by simp only [Nat.even_iff]; omega)] at hY
  · -- Otherwise `i` stays row `i` of the submatrices.
    have hi' : ((r.predAbove i : Fin (n + 1)) : ℕ) = (i : ℕ) := by
      rw [Fin.predAbove_of_le_castSucc _ _ (not_lt.mp hri), Fin.coe_castPred]
    rw [hi'] at hX hY
    rw [ite_eq_right hri] at h
    refine nonneg_mul_of_mul_eq hD (hΔ k) (hΔ _) h ?_ ?_
    · rw [mul_one]
      rwa [ite_eq_right (show ¬((i : ℕ) < m + 1) by omega), sub_zero] at hX
    · rw [mul_one]
      rwa [ite_eq_right (show ¬((i : ℕ) < m) by omega), sub_zero,
        neg_one_pow_congr (n := (i : ℕ) + 1 + (m + 1) + 1) (by simp only [Nat.even_iff]; omega),
        pow_succ, mul_neg_one] at hY

omit [IsStrictOrderedRing R] in
/-- The alternation for a matrix of order `n`, from its case `l ≤ i` for all totally nonnegative
matrices of order `n`, by reversing the order of the rows and the columns. -/
private theorem neg_one_pow_mul_det_truncRow_sub_nonneg {n : ℕ}
    (hle : ∀ A : Matrix (Fin n) (Fin n) R, A.IsTotallyNonneg → ∀ (i : Fin n) (l : ℕ), l ≤ i →
      0 ≤ (-1) ^ ((i : ℕ) + 1 + l) * (truncRow A i l).det)
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTotallyNonneg) (i : Fin n) (l : ℕ) :
    0 ≤ (-1) ^ ((i : ℕ) + 1 + l) * ((truncRow A i l).det - if (i : ℕ) < l then A.det else 0) := by
  split_ifs with hil
  · by_cases hln : n ≤ l
    · simp [truncRow_of_le A i hln]
    have h := hle _ (hA.submatrix_of_strictAnti Fin.rev_strictAnti Fin.rev_strictAnti) i.rev
      (n - l) (by rw [Fin.val_rev]; omega)
    rw [← det_sub_det_truncRow, Fin.val_rev,
      neg_one_pow_congr (n := (i : ℕ) + 1 + l + 1) (by simp only [Nat.even_iff]; omega),
      pow_succ, mul_neg_one, neg_mul, ← mul_neg, neg_sub] at h
    exact h
  · rw [sub_zero]
    exact hle A hA i l (by omega)

/-- The alternation in terms of the truncated matrices, by induction on the order. -/
private theorem forall_neg_one_pow_mul_det_truncRow_sub_nonneg (n : ℕ) :
    ∀ A : Matrix (Fin n) (Fin n) R, A.IsTotallyNonneg → ∀ (i : Fin n) (l : ℕ),
      0 ≤ (-1) ^ ((i : ℕ) + 1 + l) * ((truncRow A i l).det - if (i : ℕ) < l then A.det else 0) := by
  induction n with
  | zero => exact fun _ _ i ↦ i.elim0
  | succ n ih =>
    refine fun A hA ↦ neg_one_pow_mul_det_truncRow_sub_nonneg (fun B hB j l hl ↦ ?_) hA
    rcases n with _ | n
    · obtain rfl : l = 0 := by have := j.isLt; omega
      rw [det_truncRow_zero, mul_zero]
    · exact neg_one_pow_mul_det_truncRow_nonneg ih hB j hl

/-- **Alternation of the partial Laplace sums** (Gantmacher–Krein for the first row,
Fallat–Vishwakarma for every row). Let `A` be a totally nonnegative matrix of order `n` over a
linearly ordered commutative ring, `i` a row and `l` a natural number. The partial sum
`∑ k < l, A i k * adjugate A k i` of the expansion of `det A` along row `i` satisfies
`0 ≤ (-1) ^ (i + 1 + l) * (∑ k < l, A i k * adjugate A k i - [i < l] det A)`.

So the partial sums `P l` with `l ≤ i` alternate in sign, `(-1) ^ (i + 1 + l) * P l ≥ 0`, and those
with `l > i` alternate about `det A`, `(-1) ^ (i + 1 + l) * (P l - det A) ≥ 0`; for `l ≥ n` the
partial sum is `det A`. -/
theorem IsTotallyNonneg.neg_one_pow_mul_sum_mul_adjugate_sub_nonneg {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTotallyNonneg) (i : Fin n) (l : ℕ) :
    0 ≤ (-1) ^ ((i : ℕ) + 1 + l) *
      ((∑ k ∈ univ.filter fun k : Fin n ↦ (k : ℕ) < l, A i k * adjugate A k i) -
        if (i : ℕ) < l then A.det else 0) := by
  rw [← det_truncRow]
  exact forall_neg_one_pow_mul_det_truncRow_sub_nonneg n A hA i l

end Order

end Matrix
