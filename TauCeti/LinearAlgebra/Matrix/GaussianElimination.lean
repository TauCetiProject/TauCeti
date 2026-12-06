/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.LU

import TauCeti.Algebra.BigOperators.Finset.PartialSum

/-!
# Gaussian elimination without pivoting

Stage `k` of Gaussian elimination on a square matrix `A` indexed by `Fin n` subtracts from each
row `i > k` the multiple `A i k / A k k` of row `k`, in the columns `j ≥ k`. A zero pivot
`A k k = 0` leaves the matrix unchanged, since `A i k / 0 = 0`. After `k` stages the matrix is
`gaussReduced A k`; the pivot of stage `k` is the diagonal entry `gaussPivot A k` of
`gaussReduced A k`, and the multipliers form the unit lower triangular matrix `gaussLower A`.

A stage changes only the entries `(i, j)` with `k < i` and `k ≤ j`. So row `i` is final after
stage `i`, and column `j` is final after stage `j`; when the pivot of stage `j` is nonzero, that
stage clears column `j` below the diagonal. Accumulating the stages gives, for every row `i` and
every `m ≤ i`, the identity `A i c = (gaussReduced A m) i c + ∑_{j < m} l_ij u_jc` with
`u = gaussReduced A n`, provided the pivots of the stages before `m - 1` are nonzero. Taking
`m = i` gives `A = gaussLower A * gaussReduced A n` row by row, and taking `m = k` for the rows
below `k` gives the Schur complement form of the reduced matrix.

## Main definitions

* `Matrix.gaussStep A k`: one stage of elimination with pivot position `k`.
* `Matrix.gaussReduced A k`: the matrix after `k` stages.
* `Matrix.gaussPivot A k`: the pivot of stage `k`.
* `Matrix.gaussLower A`: the unit lower triangular matrix of the multipliers.

## Main results

* `Matrix.apply_eq_gaussReduced_add_sum`: the accumulated stages, row by row.
* `Matrix.isLU_gaussLower_gaussReduced`: if the first `n - 1` pivots are nonzero, then
  `A = gaussLower A * gaussReduced A n` is an LU factorization.
* `Matrix.isLU_leadingBlock_gaussLower_gaussReduced`: while the earlier pivots are nonzero, the
  leading principal blocks of order `k` of the factors form an LU factorization of that of `A`.
* `Matrix.det_leadingBlock_eq_prod_gaussPivot`: while the earlier pivots are nonzero, the leading
  principal minor of order `k` is the product of the first `k` pivots.
* `Matrix.gaussPivot_ne_zero_iff`: the first `n - 1` pivots are nonzero exactly when the proper
  leading principal minors are nonzero.
* `Matrix.gaussReduced_eq_schurComplement`: after `k` stages, with nonsingular leading blocks of
  orders up to `k`, the rows `i ≥ k` of the reduced matrix are those of the Schur complement
  `A₂₂ - A₂₁ A₁₁⁻¹ A₁₂` of the leading block `A₁₁` of order `k` (and vanish in the columns
  `j < k`).

## References

* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 3rd ed., Johns Hopkins University Press,
  1996, §3.2, Theorem 3.2.1 and its proof, pp. 97–98.
* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Lecture 20, p. 147.
* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002, §4.1,
  p. 195.
-/

public section

open OrderDual

namespace Matrix

section DivisionRing

variable {K : Type*} [DivisionRing K] {n : ℕ}

/-! ### The stages of elimination -/

/-- One stage of Gaussian elimination with pivot position `k`: each row `i > k` loses the multiple
`A i k / A k k` of row `k`, in the columns `j ≥ k`. A zero pivot leaves the matrix unchanged,
since `A i k / 0 = 0`. -/
def gaussStep (A : Matrix (Fin n) (Fin n) K) (k : Fin n) : Matrix (Fin n) (Fin n) K :=
  fun i j ↦ if k < i ∧ k ≤ j then A i j - A i k / A k k * A k j else A i j

/-- The defining formula of `gaussStep`. -/
theorem gaussStep_apply (A : Matrix (Fin n) (Fin n) K) (k i j : Fin n) :
    gaussStep A k i j = if k < i ∧ k ≤ j then A i j - A i k / A k k * A k j else A i j :=
  (rfl)

/-- A stage changes no row at or above the pivot row. -/
theorem gaussStep_apply_of_le (A : Matrix (Fin n) (Fin n) K) {k i : Fin n} (h : i ≤ k)
    (j : Fin n) : gaussStep A k i j = A i j := by
  rw [gaussStep_apply, ite_eq_right fun h' ↦ absurd h'.1 (not_lt.2 h)]

/-- A stage changes no column to the left of the pivot column. -/
theorem gaussStep_apply_of_lt (A : Matrix (Fin n) (Fin n) K) {k j : Fin n} (h : j < k)
    (i : Fin n) : gaussStep A k i j = A i j := by
  rw [gaussStep_apply, ite_eq_right fun h' ↦ absurd h'.2 (not_le.2 h)]

/-- Below the pivot row and from the pivot column on, a stage subtracts the multiple
`A i k / A k k` of the pivot row. -/
theorem gaussStep_apply_of_lt_of_le (A : Matrix (Fin n) (Fin n) K) {k i j : Fin n} (hi : k < i)
    (hj : k ≤ j) : gaussStep A k i j = A i j - A i k / A k k * A k j := by
  rw [gaussStep_apply, ite_eq_left ⟨hi, hj⟩]

/-- A stage with a zero pivot leaves the matrix unchanged. -/
theorem gaussStep_eq_self_of_apply_self_eq_zero (A : Matrix (Fin n) (Fin n) K) {k : Fin n}
    (h : A k k = 0) : gaussStep A k = A := by
  ext i j
  rw [gaussStep_apply, h, div_zero, zero_mul, sub_zero, ite_self]

/-- The matrix after `k` stages of Gaussian elimination without pivoting; `gaussReduced A 0` is
`A`, and the stages beyond `n` change nothing. -/
def gaussReduced (A : Matrix (Fin n) (Fin n) K) : ℕ → Matrix (Fin n) (Fin n) K
  | 0 => A
  | k + 1 => if hk : k < n then gaussStep (gaussReduced A k) ⟨k, hk⟩ else gaussReduced A k

/-- No stage has been carried out in `gaussReduced A 0`. -/
@[simp]
theorem gaussReduced_zero (A : Matrix (Fin n) (Fin n) K) : gaussReduced A 0 = A := by
  rw [gaussReduced]

/-- Stage `k < n` turns `gaussReduced A k` into `gaussReduced A (k + 1)`. -/
theorem gaussReduced_succ (A : Matrix (Fin n) (Fin n) K) {k : ℕ} (hk : k < n) :
    gaussReduced A (k + 1) = gaussStep (gaussReduced A k) ⟨k, hk⟩ := by
  rw [gaussReduced, dite_eq_left hk]

/-- The stages `k ≥ n` change nothing. -/
theorem gaussReduced_succ_of_le (A : Matrix (Fin n) (Fin n) K) {k : ℕ} (hk : n ≤ k) :
    gaussReduced A (k + 1) = gaussReduced A k := by
  rw [gaussReduced, dite_eq_right (not_lt.2 hk)]

/-- The pivot of stage `k` of Gaussian elimination without pivoting: the diagonal entry `(k, k)`
of the matrix after `k` stages. -/
def gaussPivot (A : Matrix (Fin n) (Fin n) K) (k : Fin n) : K :=
  gaussReduced A k k k

/-- The defining formula of `gaussPivot`. -/
theorem gaussPivot_def (A : Matrix (Fin n) (Fin n) K) (k : Fin n) :
    gaussPivot A k = gaussReduced A k k k :=
  (rfl)

/-- The unit lower triangular matrix of the multipliers of Gaussian elimination without pivoting:
below the diagonal, the entry `(i, j)` is the multiplier `gaussReduced A j i j / gaussPivot A j`
of stage `j` for row `i`. -/
def gaussLower (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  fun i j ↦ if j < i then gaussReduced A j i j / gaussPivot A j else if i = j then 1 else 0

/-- The defining formula of `gaussLower`. -/
theorem gaussLower_apply (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    gaussLower A i j =
      if j < i then gaussReduced A j i j / gaussPivot A j else if i = j then 1 else 0 :=
  (rfl)

/-- Below the diagonal, `gaussLower A` holds the multipliers. -/
theorem gaussLower_apply_of_lt (A : Matrix (Fin n) (Fin n) K) {i j : Fin n} (h : j < i) :
    gaussLower A i j = gaussReduced A j i j / gaussPivot A j := by
  rw [gaussLower_apply, ite_eq_left h]

/-- `gaussLower A` has ones on its diagonal. -/
@[simp]
theorem gaussLower_apply_self (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    gaussLower A i i = 1 := by
  rw [gaussLower_apply, ite_eq_right (lt_irrefl i), ite_eq_left rfl]

/-- `gaussLower A` vanishes above the diagonal. -/
theorem gaussLower_apply_eq_zero_of_lt (A : Matrix (Fin n) (Fin n) K) {i j : Fin n} (h : i < j) :
    gaussLower A i j = 0 := by
  rw [gaussLower_apply, ite_eq_right (not_lt.2 h.le), ite_eq_right h.ne]

/-- `gaussLower A` is lower triangular. -/
theorem isLowerTriangular_gaussLower (A : Matrix (Fin n) (Fin n) K) :
    (gaussLower A).IsLowerTriangular :=
  fun _ _ hij ↦ gaussLower_apply_eq_zero_of_lt A (toDual_lt_toDual.mp hij)

/-! ### Which entries the stages change -/

/-- Stage `m` changes no row `i ≤ m`. -/
theorem gaussReduced_succ_apply_of_le (A : Matrix (Fin n) (Fin n) K) {m : ℕ} {i : Fin n}
    (hi : (i : ℕ) ≤ m) (j : Fin n) : gaussReduced A (m + 1) i j = gaussReduced A m i j := by
  rcases lt_or_ge m n with hm | hm
  · rw [gaussReduced_succ A hm, gaussStep_apply_of_le _ (Fin.le_def.2 hi)]
  · rw [gaussReduced_succ_of_le A hm]

/-- Stage `m` changes no column `j < m`. -/
theorem gaussReduced_succ_apply_of_lt (A : Matrix (Fin n) (Fin n) K) {m : ℕ} {j : Fin n}
    (hj : (j : ℕ) < m) (i : Fin n) : gaussReduced A (m + 1) i j = gaussReduced A m i j := by
  rcases lt_or_ge m n with hm | hm
  · rw [gaussReduced_succ A hm, gaussStep_apply_of_lt _ (Fin.lt_def.2 hj)]
  · rw [gaussReduced_succ_of_le A hm]

/-- Row `i` is final after stage `i`: `gaussReduced A m i j = gaussReduced A i i j` for
`i ≤ m`. -/
theorem gaussReduced_apply_of_le (A : Matrix (Fin n) (Fin n) K) {m : ℕ} {i : Fin n}
    (hi : (i : ℕ) ≤ m) (j : Fin n) : gaussReduced A m i j = gaussReduced A i i j := by
  induction m, hi using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [gaussReduced_succ_apply_of_le A hm, ih]

/-- Column `j` is final after stage `j`: `gaussReduced A m i j = gaussReduced A (j + 1) i j`
for `j < m`. -/
theorem gaussReduced_apply_of_lt (A : Matrix (Fin n) (Fin n) K) {m : ℕ} {j : Fin n}
    (hj : (j : ℕ) < m) (i : Fin n) : gaussReduced A m i j = gaussReduced A (j + 1) i j := by
  induction m, Nat.succ_le_of_lt hj using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [gaussReduced_succ_apply_of_lt A (by omega), ih (by omega)]

/-- The diagonal entry `(i, i)` is the pivot of stage `i` from that stage on. -/
theorem gaussReduced_apply_self (A : Matrix (Fin n) (Fin n) K) {m : ℕ} {i : Fin n}
    (hi : (i : ℕ) ≤ m) : gaussReduced A m i i = gaussPivot A i := by
  rw [gaussReduced_apply_of_le A hi, gaussPivot_def]

/-- A stage with a nonzero pivot clears its column below the diagonal, for good. -/
theorem gaussReduced_apply_eq_zero (A : Matrix (Fin n) (Fin n) K) {m : ℕ} {i j : Fin n}
    (hji : j < i) (hjm : (j : ℕ) < m) (hp : gaussPivot A j ≠ 0) : gaussReduced A m i j = 0 := by
  rw [gaussReduced_apply_of_lt A hjm, gaussReduced_succ A j.isLt, Fin.eta,
    gaussStep_apply_of_lt_of_le _ hji le_rfl, ← gaussPivot_def, div_mul_cancel₀ _ hp, sub_self]

/-- If the first `n - 1` pivots are nonzero, then the matrix after `n` stages is upper
triangular. -/
theorem isUpperTriangular_gaussReduced (A : Matrix (Fin n) (Fin n) K)
    (h : ∀ k : Fin n, (k : ℕ) + 1 < n → gaussPivot A k ≠ 0) :
    (gaussReduced A n).IsUpperTriangular := by
  intro i j hji
  -- `IsUpperTriangular` is `BlockTriangular id`, so `hji` compares `id`-images
  have hji : j < i := hji
  exact gaussReduced_apply_eq_zero A hji j.isLt (h j (by have := i.isLt; omega))

/-! ### Elimination computes the LU factorization -/

/-- One stage in the accumulated form: below row `m`, stage `m` subtracts the multiplier of row
`i` times row `m` of the final matrix. -/
private theorem gaussReduced_succ_apply_eq_sub (A : Matrix (Fin n) (Fin n) K) {m : ℕ}
    {i : Fin n} (hmi : m < (i : ℕ)) (h : ∀ j : Fin n, (j : ℕ) < m → gaussPivot A j ≠ 0)
    (c : Fin n) :
    gaussReduced A (m + 1) i c = gaussReduced A m i c -
      gaussLower A i ⟨m, hmi.trans i.isLt⟩ * gaussReduced A n ⟨m, hmi.trans i.isLt⟩ c := by
  have hmn : m < n := hmi.trans i.isLt
  have hpi : (⟨m, hmn⟩ : Fin n) < i := Fin.lt_def.2 hmi
  rcases lt_or_ge (c : ℕ) m with hc | hc
  · rw [gaussReduced_succ_apply_of_lt A hc,
      gaussReduced_apply_eq_zero A (Fin.lt_def.2 hc : c < ⟨m, hmn⟩) c.isLt (h c hc), mul_zero,
      sub_zero]
  · rw [gaussReduced_succ A hmn, gaussStep_apply_of_lt_of_le _ hpi (Fin.le_def.2 hc),
      gaussLower_apply_of_lt A hpi, gaussPivot_def,
      gaussReduced_apply_of_le A (m := n) (i := ⟨m, hmn⟩) hmn.le]

/-- **Accumulated elimination.** If the pivots of the stages `j` with `j + 1 < m` are nonzero,
then for every row `i ≥ m`, `A i c` is the entry of the matrix after `m` stages plus the sum over
the stages `j < m` of the multiplier `l_ij` times the entry `(j, c)` of the final matrix. -/
theorem apply_eq_gaussReduced_add_sum (A : Matrix (Fin n) (Fin n) K) {m : ℕ} {i : Fin n}
    (hm : m ≤ (i : ℕ)) (h : ∀ j : Fin n, (j : ℕ) + 1 < m → gaussPivot A j ≠ 0) (c : Fin n) :
    A i c = gaussReduced A m i c +
      ∑ j : Fin n, if (j : ℕ) < m then gaussLower A i j * gaussReduced A n j c else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmn : m < n := by have := i.isLt; omega
    set p : Fin n := ⟨m, hmn⟩
    have hsplit (j : Fin n) :
        (if (j : ℕ) < m + 1 then gaussLower A i j * gaussReduced A n j c else 0) =
          (if (j : ℕ) < m then gaussLower A i j * gaussReduced A n j c else 0) +
            if j = p then gaussLower A i j * gaussReduced A n j c else 0 := by
      split_ifs <;> simp_all [p, Fin.ext_iff] <;> omega
    rw [ih (by omega) fun j hj ↦ h j (by omega),
      gaussReduced_succ_apply_eq_sub A (by omega) (fun j hj ↦ h j (by omega)) c]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    abel

/-- If the pivots of the stages `j` with `j + 1 < i` are nonzero, then row `i` of `A` is row `i`
of `gaussLower A * gaussReduced A n`. -/
theorem apply_eq_gaussLower_mul_gaussReduced_apply (A : Matrix (Fin n) (Fin n) K) {i : Fin n}
    (h : ∀ j : Fin n, (j : ℕ) + 1 < i → gaussPivot A j ≠ 0) (c : Fin n) :
    A i c = (gaussLower A * gaussReduced A n) i c := by
  have hsplit (j : Fin n) : gaussLower A i j * gaussReduced A n j c =
      (if (j : ℕ) < i then gaussLower A i j * gaussReduced A n j c else 0) +
        if j = i then gaussReduced A n j c else 0 := by
    rcases lt_trichotomy j i with hj | rfl | hj
    · simp [Fin.lt_def.1 hj, hj.ne]
    · simp
    · simp [gaussLower_apply_eq_zero_of_lt A hj, not_lt.2 (Fin.le_def.1 hj.le), hj.ne']
  rw [apply_eq_gaussReduced_add_sum A le_rfl h c, Matrix.mul_apply,
    Finset.sum_congr rfl fun j _ ↦ hsplit j]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [gaussReduced_apply_of_le A i.isLt.le, add_comm]

/-- **Elimination computes the LU factorization.** If elimination without pivoting meets no zero
pivot in its first `n - 1` stages, then `A = gaussLower A * gaussReduced A n` is an LU
factorization. -/
theorem isLU_gaussLower_gaussReduced (A : Matrix (Fin n) (Fin n) K)
    (h : ∀ k : Fin n, (k : ℕ) + 1 < n → gaussPivot A k ≠ 0) :
    IsLU A (gaussLower A) (gaussReduced A n) where
  isLowerTriangular := isLowerTriangular_gaussLower A
  left_apply_self := gaussLower_apply_self A
  isUpperTriangular := isUpperTriangular_gaussReduced A h
  mul_eq := by
    ext i c
    exact (apply_eq_gaussLower_mul_gaussReduced_apply A
      (fun j hj ↦ h j (by have := i.isLt; omega)) c).symm

/-- If the pivots of the stages `j` with `j + 1 < k` are nonzero, then the leading principal block
of order `k` of `A` is the product of those of `gaussLower A` and `gaussReduced A n`. -/
theorem leadingBlock_eq_gaussLower_mul_gaussReduced (A : Matrix (Fin n) (Fin n) K) (k : ℕ)
    (hk : k ≤ n) (h : ∀ j : Fin n, (j : ℕ) + 1 < k → gaussPivot A j ≠ 0) :
    A.leadingBlock k hk =
      (gaussLower A).leadingBlock k hk * (gaussReduced A n).leadingBlock k hk := by
  rw [← leadingBlock_mul_of_isLowerTriangular (isLowerTriangular_gaussLower A)]
  ext a c
  simp only [leadingBlock_apply]
  exact apply_eq_gaussLower_mul_gaussReduced_apply A
    (fun j hj ↦ h j (by have := a.isLt; simp only [Fin.val_castLE] at hj; omega)) _

/-- If the pivots of the stages `j` with `j + 1 < k` are nonzero, then the leading principal block
of order `k` of `gaussReduced A n` is upper triangular. -/
theorem isUpperTriangular_leadingBlock_gaussReduced (A : Matrix (Fin n) (Fin n) K) (k : ℕ)
    (hk : k ≤ n) (h : ∀ j : Fin n, (j : ℕ) + 1 < k → gaussPivot A j ≠ 0) :
    ((gaussReduced A n).leadingBlock k hk).IsUpperTriangular := by
  intro a b hba
  -- `IsUpperTriangular` is `BlockTriangular id`, so `hba` compares `id`-images
  have hba : b < a := hba
  have := a.isLt
  rw [leadingBlock_apply]
  exact gaussReduced_apply_eq_zero A (Fin.strictMono_castLE hk hba) (Fin.castLE hk b).isLt
    (h _ (by simp only [Fin.val_castLE]; omega))

/-- If the pivots of the stages `j` with `j + 1 < k` are nonzero, then the leading principal
blocks of order `k` of `gaussLower A` and `gaussReduced A n` form an LU factorization of that of
`A`. -/
theorem isLU_leadingBlock_gaussLower_gaussReduced (A : Matrix (Fin n) (Fin n) K) (k : ℕ)
    (hk : k ≤ n) (h : ∀ j : Fin n, (j : ℕ) + 1 < k → gaussPivot A j ≠ 0) :
    IsLU (A.leadingBlock k hk) ((gaussLower A).leadingBlock k hk)
      ((gaussReduced A n).leadingBlock k hk) where
  isLowerTriangular := (isLowerTriangular_gaussLower A).leadingBlock k hk
  left_apply_self a := by rw [leadingBlock_apply, gaussLower_apply_self]
  isUpperTriangular := isUpperTriangular_leadingBlock_gaussReduced A k hk h
  mul_eq := (leadingBlock_eq_gaussLower_mul_gaussReduced A k hk h).symm

end DivisionRing

/-! ### Pivots, leading minors and Schur complements -/

section Field

variable {K : Type*} [Field K] {n : ℕ}

/-- **Leading minors are products of pivots.** While the pivots of the stages `j` with
`j + 1 < k` are nonzero, the leading principal minor of order `k` is the product of the first `k`
pivots. -/
theorem det_leadingBlock_eq_prod_gaussPivot (A : Matrix (Fin n) (Fin n) K) (k : ℕ)
    (hk : k ≤ n) (h : ∀ i : Fin n, (i : ℕ) + 1 < k → gaussPivot A i ≠ 0) :
    (A.leadingBlock k hk).det = ∏ i : Fin k, gaussPivot A (Fin.castLE hk i) := by
  rw [← leadingBlock_self (A.leadingBlock k hk),
    (isLU_leadingBlock_gaussLower_gaussReduced A k hk h).det_leadingBlock k le_rfl]
  simp only [Fin.castLE_rfl, id_eq, leadingBlock_apply]
  exact Finset.prod_congr rfl fun i _ ↦ gaussReduced_apply_self A (Fin.castLE hk i).isLt.le

/-- If the leading principal minors of the orders `j ≤ m` are nonzero, then the pivots of the
stages `k < m` are nonzero. -/
theorem gaussPivot_ne_zero_of_det_leadingBlock_ne_zero (A : Matrix (Fin n) (Fin n) K) {m : ℕ}
    (h : ∀ j (hj : j ≤ n), j ≤ m → (A.leadingBlock j hj).det ≠ 0) (k : Fin n)
    (hk : (k : ℕ) < m) : gaussPivot A k ≠ 0 := by
  induction k using WellFoundedLT.induction with
  | _ k ih =>
    have hdet := h (k + 1) k.isLt hk
    rw [det_leadingBlock_eq_prod_gaussPivot A (k + 1) k.isLt fun i hi ↦
      ih i (Fin.lt_def.2 (by omega)) (by omega)] at hdet
    have hlast : Fin.castLE k.isLt (Fin.last k) = k := Fin.ext (by simp)
    have := Finset.prod_ne_zero_iff.1 hdet (Fin.last k) (Finset.mem_univ _)
    rwa [hlast] at this

/-- **Pivots and minors.** Elimination without pivoting meets no zero pivot in its first `n - 1`
stages exactly when the proper leading principal minors, of orders `0, …, n - 1`, are
nonzero. -/
theorem gaussPivot_ne_zero_iff (A : Matrix (Fin n) (Fin n) K) :
    (∀ k : Fin n, (k : ℕ) + 1 < n → gaussPivot A k ≠ 0) ↔
      ∀ k (hk : k < n), (A.leadingBlock k hk.le).det ≠ 0 := by
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · rw [det_leadingBlock_eq_prod_gaussPivot A k hk.le fun i hi ↦ h i (by omega)]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ h _ (by simp only [Fin.val_castLE]; omega)
  · exact gaussPivot_ne_zero_of_det_leadingBlock_ne_zero A
      (fun j hj hjm ↦ h j (by omega)) k (m := n - 1) (by omega)

/-- The rows `b < k` of `A` in terms of the leading blocks of order `k` of the factors, while the
pivots of the stages `j` with `j + 1 < k` are nonzero. -/
private theorem apply_castLE_eq_sum_gaussLower_mul (A : Matrix (Fin n) (Fin n) K) (k : ℕ)
    (hk : k ≤ n) (h : ∀ c : Fin n, (c : ℕ) + 1 < k → gaussPivot A c ≠ 0) (b : Fin k)
    (j : Fin n) : A (Fin.castLE hk b) j = ∑ b' : Fin k, gaussLower A (Fin.castLE hk b)
      (Fin.castLE hk b') * gaussReduced A n (Fin.castLE hk b') j := by
  rw [apply_eq_gaussLower_mul_gaussReduced_apply A
    (fun c hc ↦ h c (by simp only [Fin.val_castLE] at hc; omega)) j, Matrix.mul_apply]
  -- The terms with `k ≤ j'` vanish, since `gaussLower A` is lower triangular.
  rw [← Finset.sum_filter_of_ne (p := fun j' : Fin n ↦ (j' : ℕ) < k) fun j' _ hne ↦ ?_,
    ← TauCeti.prefixSum_def, TauCeti.prefixSum_eq_sum_castLE hk]
  by_contra hkj
  rw [gaussLower_apply_eq_zero_of_lt A (Fin.lt_def.2 (by simp only [Fin.val_castLE]; omega)),
    zero_mul] at hne
  exact hne rfl

/-- **Reduced matrices are Schur complements.** If the leading principal minors of the orders
`j ≤ k` are nonzero, then after `k` stages the rows `i ≥ k` of the reduced matrix are the rows of
the Schur complement `A₂₂ - A₂₁ A₁₁⁻¹ A₁₂` of the leading principal block `A₁₁` of order `k`, in
every column `j`; in the columns `j < k` both sides vanish. -/
theorem gaussReduced_eq_schurComplement (A : Matrix (Fin n) (Fin n) K) (k : ℕ) (hk : k ≤ n)
    (h : ∀ j (hj : j ≤ k), (A.leadingBlock j (hj.trans hk)).det ≠ 0) (i j : Fin n)
    (hi : k ≤ i) :
    gaussReduced A k i j =
      A i j - ∑ a : Fin k, ∑ b : Fin k,
        A i (Fin.castLE hk a) * (A.leadingBlock k hk)⁻¹ a b * A (Fin.castLE hk b) j := by
  have hp : ∀ c : Fin n, (c : ℕ) < k → gaussPivot A c ≠ 0 :=
    gaussPivot_ne_zero_of_det_leadingBlock_ne_zero A fun j' _ hj'k ↦ h j' hj'k
  have hH : ∀ c : Fin n, (c : ℕ) + 1 < k → gaussPivot A c ≠ 0 := fun c hc ↦ hp c (by omega)
  set L := (gaussLower A).leadingBlock k hk
  set U := (gaussReduced A n).leadingBlock k hk
  have hLU := leadingBlock_eq_gaussLower_mul_gaussReduced A k hk hH
  have hL : L.det = 1 :=
    (isLU_leadingBlock_gaussLower_gaussReduced A k hk hH).blockUnitriangular.det_eq_one
  have hU : IsUnit U.det := by
    have := h k le_rfl
    rw [hLU, det_mul, hL, one_mul] at this
    exact this.isUnit
  -- the multipliers of row `i` and column `j` of the final matrix, on the first `k` indices
  set x : Fin k → K := fun b ↦ gaussLower A i (Fin.castLE hk b)
  set y : Fin k → K := fun b ↦ gaussReduced A n (Fin.castLE hk b) j
  have hsum (c : Fin n) : (∑ j' : Fin n, if (j' : ℕ) < k then
      gaussLower A i j' * gaussReduced A n j' c else 0) =
        ∑ b : Fin k, x b * gaussReduced A n (Fin.castLE hk b) c := by
    rw [← Finset.sum_filter, ← TauCeti.prefixSum_def, TauCeti.prefixSum_eq_sum_castLE hk]
  have hrow (a : Fin k) : A i (Fin.castLE hk a) = (x ᵥ* U) a := by
    rw [apply_eq_gaussReduced_add_sum A hi hH, gaussReduced_apply_eq_zero A
      (Fin.lt_def.2 (by simp only [Fin.val_castLE]; omega)) (by simp) (hp _ (by simp)),
      zero_add, hsum]
    simp [vecMul, dotProduct, U]
  have hcol (b : Fin k) : A (Fin.castLE hk b) j = (L *ᵥ y) b := by
    rw [apply_castLE_eq_sum_gaussLower_mul A k hk hH b j]
    simp [mulVec, dotProduct, L, y]
  have hM : U * (A.leadingBlock k hk)⁻¹ * L = 1 := by
    rw [hLU, Matrix.mul_inv_rev, ← Matrix.mul_assoc, mul_nonsing_inv _ hU, Matrix.one_mul,
      nonsing_inv_mul _ (by rw [hL]; exact isUnit_one)]
  have hdouble : ∑ a : Fin k, ∑ b : Fin k,
      A i (Fin.castLE hk a) * (A.leadingBlock k hk)⁻¹ a b * A (Fin.castLE hk b) j = x ⬝ᵥ y := by
    simp_rw [hrow, hcol]
    have h2 (u v : Fin k → K) (M : Matrix (Fin k) (Fin k) K) :
        ∑ a, ∑ b, u a * M a b * v b = u ⬝ᵥ (M *ᵥ v) := by
      simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    rw [h2, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hM, one_mulVec]
  have hT := apply_eq_gaussReduced_add_sum A hi hH j
  rw [hsum] at hT
  rw [hdouble]
  simp only [dotProduct, y]
  exact eq_sub_of_add_eq hT.symm

end Field

end Matrix
