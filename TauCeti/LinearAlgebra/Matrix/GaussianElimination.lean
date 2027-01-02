/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.LU

public import TauCeti.Algebra.BigOperators.Finset.PartialSum

public import TauCeti.LinearAlgebra.Matrix.Triangular.StrictPart

import Mathlib.Algebra.Order.GroupWithZero.Basic
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.Order.Fin.Basic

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
every `m ≤ i`, the identity `A i c = (gaussReduced A m) i c + ∑_{j < m} l_ij u_jc` (a
`TauCeti.prefixSum`) with
`u = gaussReduced A n`, provided the rows `j < m` of `u` vanish left of the diagonal, as they do
when the pivots of the stages before `m - 1` are nonzero. Taking `m = i` gives
`A = gaussLower A * gaussReduced A n` row by row, and taking `m = k` for the rows below `k` gives
the Schur complement form of the reduced matrix.

## Main definitions

* `Matrix.gaussStep A k`: one stage of elimination with pivot position `k`.
* `Matrix.gaussReduced A k`: the matrix after `k` stages.
* `Matrix.gaussPivot A k`: the pivot of stage `k`.
* `Matrix.gaussLower A`: the unit lower triangular matrix of the multipliers.

## Main results

* `Matrix.gaussReduced_apply_nonpos`: with nonnegative pivots, elimination preserves nonpositivity
  off the diagonal.
* `Matrix.apply_eq_gaussReduced_add_prefixSum`: the accumulated stages, row by row.
* `Matrix.isLU_gaussLower_gaussReduced`: if the first `n - 1` pivots are nonzero, then
  `A = gaussLower A * gaussReduced A n` is an LU factorization.
* `Matrix.isLU_gaussLower_gaussReduced_iff`: more generally, it is one exactly when
  `gaussReduced A n` is upper triangular, zero pivots allowed.
* `Matrix.gaussStep_submatrix`: a stage at `k` commutes with every permutation of the rows below
  row `k`, and more generally with a reindexing of the rows that fixes row `k` and keeps the rows
  below it below it.
* `Matrix.isLU_leadingBlock_gaussLower_gaussReduced`: while the earlier pivots are nonzero, the
  leading principal blocks of order `k` of the factors form an LU factorization of that of `A`.
* `Matrix.det_leadingBlock_eq_prod_gaussPivot`: while the earlier pivots are nonzero, the leading
  principal minor of order `k` is the product of the first `k` pivots.
* `Matrix.det_leadingBlock_succ_eq_mul_gaussPivot` and
  `Matrix.gaussPivot_eq_det_leadingBlock_succ_div`: until and including the first zero pivot,
  each pivot is the ratio of successive leading principal minors.
* `Matrix.gaussPivot_ne_zero_iff`: the first `n - 1` pivots are nonzero exactly when the proper
  leading principal minors are nonzero.
* `Matrix.gaussReduced_eq_schurComplement`: after `k` stages, with nonsingular leading blocks of
  orders up to `k`, the rows `i ≥ k` of the reduced matrix are those of the Schur complement
  `A₂₂ - A₂₁ A₁₁⁻¹ A₁₂` of the leading block `A₁₁` of order `k` (and vanish in the columns
  `j < k`).
* `Matrix.det_gaussReduced`: while the earlier pivots are nonzero, elimination preserves the
  determinant.
* `Matrix.gaussLower_mul_diagonal_gaussPivot_mul_transpose`: if `A` is symmetric and
  `gaussReduced A n` is upper triangular (for instance, if the first `n - 1` pivots are nonzero),
  then `A = L D Lᵀ` for `L = gaussLower A` and the diagonal matrix `D` of the pivots.
* `Matrix.dotProduct_mulVec_eq_sum_gaussPivot_mul_sq`: under the same hypotheses, completing the
  square writes `xᵀ A x` as `∑ᵢ pᵢ (xᵢ + ∑_{j > i} lⱼᵢ xⱼ)²`, with the pivots `pᵢ` as weights.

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

/-- A stage at `k` commutes with a reindexing `σ` of the rows that fixes row `k` and keeps the
rows below row `k` below it, and the others above or on it: reindexing first or after the stage
gives the same matrix. This applies to every permutation of the rows below row `k`. -/
theorem gaussStep_submatrix (A : Matrix (Fin n) (Fin n) K) {σ : Fin n → Fin n} {k : Fin n}
    (hk : σ k = k) (hσ : ∀ i, k < σ i ↔ k < i) :
    gaussStep (A.submatrix σ id) k = (gaussStep A k).submatrix σ id := by
  ext i j
  simp only [gaussStep_apply, submatrix_apply, id_eq, hk, hσ]

/-- A stage with a zero pivot leaves the matrix unchanged. -/
theorem gaussStep_eq_self_of_apply_self_eq_zero (A : Matrix (Fin n) (Fin n) K) {k : Fin n}
    (h : A k k = 0) : gaussStep A k = A := by
  ext i j
  rw [gaussStep_apply, h]
  simp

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
  1 + strictLowerPart (of fun (i j : Fin n) ↦ gaussReduced A j i j / gaussPivot A j)

/-- The defining formula of `gaussLower`. -/
theorem gaussLower_apply (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    gaussLower A i j =
      if j < i then gaussReduced A j i j / gaussPivot A j else if i = j then 1 else 0 := by
  by_cases h : j < i
  · simp [gaussLower, h, h.ne']
  · simp [gaussLower, h, Matrix.one_apply]

/-- Below the diagonal, `gaussLower A` holds the multipliers. -/
theorem gaussLower_apply_of_lt (A : Matrix (Fin n) (Fin n) K) {i j : Fin n} (h : j < i) :
    gaussLower A i j = gaussReduced A j i j / gaussPivot A j := by
  rw [gaussLower_apply, ite_eq_left h]

/-- `gaussLower A` has ones on its diagonal. -/
@[simp]
theorem gaussLower_apply_self (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    gaussLower A i i = 1 := by
  rw [gaussLower_apply, ite_eq_right (lt_irrefl i), ite_eq_left rfl]

/-- `gaussLower A` is lower triangular. -/
theorem isLowerTriangular_gaussLower (A : Matrix (Fin n) (Fin n) K) :
    (gaussLower A).IsLowerTriangular :=
  blockTriangular_one.add (isLowerTriangular_strictLowerPart _)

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
  exact (Nat.rel_of_forall_rel_succ_of_le_of_le Eq
    (fun m hm ↦ (gaussReduced_succ_apply_of_le A hm j).symm) le_rfl hi).symm

/-- Column `j` is final after stage `j`: `gaussReduced A m i j = gaussReduced A (j + 1) i j`
for `j < m`. -/
theorem gaussReduced_apply_of_lt (A : Matrix (Fin n) (Fin n) K) {m : ℕ} {j : Fin n}
    (hj : (j : ℕ) < m) (i : Fin n) : gaussReduced A m i j = gaussReduced A (j + 1) i j := by
  exact (Nat.rel_of_forall_rel_succ_of_le_of_le Eq (a := (j : ℕ) + 1)
    (f := fun m ↦ gaussReduced A m i j)
    (fun m hm ↦ (gaussReduced_succ_apply_of_lt A (by omega) i).symm)
    le_rfl (Nat.succ_le_of_lt hj)).symm

/-- The diagonal entry `(i, i)` is the pivot of stage `i` from that stage on. -/
theorem gaussReduced_apply_self (A : Matrix (Fin n) (Fin n) K) {m : ℕ} {i : Fin n}
    (hi : (i : ℕ) ≤ m) : gaussReduced A m i i = gaussPivot A i := by
  rw [gaussReduced_apply_of_le A hi, gaussPivot_def]

/-- A stage with a nonzero pivot clears its column below the diagonal, for good. -/
theorem gaussReduced_apply_eq_zero (A : Matrix (Fin n) (Fin n) K) {m : ℕ} {i j : Fin n}
    (hji : j < i) (hjm : (j : ℕ) < m) (hp : gaussPivot A j ≠ 0) : gaussReduced A m i j = 0 := by
  rw [gaussReduced_apply_of_lt A hjm, gaussReduced_succ A j.isLt, Fin.eta,
    gaussStep_apply_of_lt_of_le _ hji le_rfl, ← gaussPivot_def]
  simp [div_mul_cancel₀ _ hp]

/-- Elimination with nonnegative pivots preserves nonpositivity off the diagonal. -/
theorem gaussReduced_apply_nonpos [PartialOrder K] [IsStrictOrderedRing K]
    [MulPosReflectLT K]
    {A : Matrix (Fin n) (Fin n) K} (hA : ∀ i j, i ≠ j → A i j ≤ 0) {k : ℕ}
    (hp : ∀ v : Fin n, (v : ℕ) < k → 0 ≤ gaussPivot A v) {i j : Fin n} (hij : i ≠ j) :
    gaussReduced A k i j ≤ 0 := by
  induction k generalizing i j with
  | zero => simpa only [gaussReduced_zero] using hA i j hij
  | succ k ih =>
    have hp' (w : Fin n) (hw : (w : ℕ) < k) : 0 ≤ gaussPivot A w := hp w (by omega)
    rcases le_or_gt (i : ℕ) k with hi | hi
    · rw [gaussReduced_succ_apply_of_le A hi]
      exact ih hp' hij
    rcases lt_or_ge (j : ℕ) k with hj | hj
    · rw [gaussReduced_succ_apply_of_lt A hj]
      exact ih hp' hij
    have hk := hi.trans i.isLt
    let v : Fin n := ⟨k, hk⟩
    have hvi : v < i := Fin.lt_def.2 hi
    have hvj : v ≤ j := Fin.le_def.2 hj
    have hpv : 0 ≤ gaussReduced A k v v := by
      simpa only [gaussPivot_def, v] using hp v (Nat.lt_succ_self k)
    rw [gaussReduced_succ A hk, gaussStep_apply_of_lt_of_le _ hvi hvj]
    rcases hvj.eq_or_lt with rfl | hvj
    · by_cases hz : gaussReduced A k v v = 0
      · rw [hz, div_zero, zero_mul, sub_zero]
        exact ih hp' hij
      rw [div_mul_cancel₀ _ hz, sub_self]
    exact sub_nonpos_of_le ((ih hp' hij).trans (mul_nonneg_of_nonpos_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (ih hp' hvi.ne') hpv) (ih hp' hvj.ne)))

/-- If the pivots of the stages `j` with `j + 1 < m` are nonzero, then the rows `j < m` of the
final matrix vanish left of the diagonal. -/
theorem gaussReduced_apply_eq_zero_of_gaussPivot_ne_zero (A : Matrix (Fin n) (Fin n) K) {m : ℕ}
    (h : ∀ j : Fin n, (j : ℕ) + 1 < m → gaussPivot A j ≠ 0) :
    ∀ j c : Fin n, c < j → (j : ℕ) < m → gaussReduced A n j c = 0 :=
  fun _ c hcj hj ↦
    gaussReduced_apply_eq_zero A hcj c.isLt (h c (by rw [Fin.lt_def] at hcj; omega))

/-! ### Elimination computes the LU factorization -/

/-- One stage in the accumulated form: below row `m`, stage `m` subtracts the multiplier of row
`i` times row `m` of the final matrix, provided row `m` of the final matrix vanishes left of the
diagonal. -/
private theorem gaussReduced_succ_apply_eq_sub (A : Matrix (Fin n) (Fin n) K) {m i : Fin n}
    (hmi : m < i) (h : ∀ c : Fin n, c < m → gaussReduced A n m c = 0) (c : Fin n) :
    gaussReduced A (m + 1) i c = gaussReduced A m i c -
      gaussLower A i m * gaussReduced A n m c := by
  rcases lt_or_ge (c : ℕ) m with hc | hc
  · rw [gaussReduced_succ_apply_of_lt A hc, h c (Fin.lt_def.2 hc)]
    simp
  · rw [gaussReduced_succ A m.isLt, Fin.eta,
      gaussStep_apply_of_lt_of_le _ hmi (Fin.le_def.2 hc),
      gaussLower_apply_of_lt A hmi, gaussPivot_def,
      gaussReduced_apply_of_le A (m := n) (i := m) m.isLt.le]

/-- **Accumulated elimination.** If the rows `j < m` of the final matrix vanish left of the
diagonal, then for every row `i ≥ m`, `A i c` is the entry of the matrix after `m` stages plus
the sum over the stages `j < m` of the multiplier `l_ij` times the entry `(j, c)` of the final
matrix. Nonzero pivots in the stages `j` with `j + 1 < m` give the hypothesis, by
`gaussReduced_apply_eq_zero`. -/
theorem apply_eq_gaussReduced_add_prefixSum (A : Matrix (Fin n) (Fin n) K) {m : ℕ} {i : Fin n}
    (hm : m ≤ (i : ℕ)) (h : ∀ j c : Fin n, c < j → (j : ℕ) < m → gaussReduced A n j c = 0)
    (c : Fin n) :
    A i c = gaussReduced A m i c +
      TauCeti.prefixSum m fun j ↦ gaussLower A i j * gaussReduced A n j c := by
  rw [TauCeti.prefixSum_eq_sum_castLE (hm.trans i.isLt.le)]
  have hstep (j : Fin m) :
      gaussLower A i (Fin.castLE (hm.trans i.isLt.le) j) *
          gaussReduced A n (Fin.castLE (hm.trans i.isLt.le) j) c =
        gaussReduced A j i c - gaussReduced A (j + 1) i c := by
    have hstage := gaussReduced_succ_apply_eq_sub A
      (m := Fin.castLE (hm.trans i.isLt.le) j) (i := i)
      (Fin.lt_def.2 (by simp only [Fin.val_castLE]; have := j.isLt; omega))
      (fun l hl ↦ h _ l hl (by simp only [Fin.val_castLE]; have := j.isLt; omega)) c
    simp only [Fin.val_castLE] at hstage
    rw [hstage]
    abel
  rw [Finset.sum_congr rfl fun j _ ↦ hstep j, Fin.sum_univ_eq_sum_range
    (fun t ↦ gaussReduced A t i c - gaussReduced A (t + 1) i c),
    Finset.sum_range_sub', gaussReduced_zero]
  abel

/-- If the rows `j < i` of `gaussReduced A n` vanish left of the diagonal, then row `i` of `A` is
row `i` of `gaussLower A * gaussReduced A n`. -/
theorem apply_eq_gaussLower_mul_gaussReduced_apply (A : Matrix (Fin n) (Fin n) K) {i : Fin n}
    (h : ∀ j c : Fin n, c < j → j < i → gaussReduced A n j c = 0) (c : Fin n) :
    A i c = (gaussLower A * gaussReduced A n) i c := by
  have htrunc : (gaussLower A * gaussReduced A n) i c =
      TauCeti.prefixSum (i + 1) fun j ↦ gaussLower A i j * gaussReduced A n j c := by
    have hprod := congrArg (fun M ↦ M (Fin.last i) c)
      ((isLowerTriangular_gaussLower A).submatrix_mul (gaussReduced A n)
        (Fin.castLE_injective i.isLt) (Fin.isLowerSet_range_castLE i.isLt) id)
    have hlast : Fin.castLE i.isLt (Fin.last i) = i := Fin.ext (by simp)
    rw [TauCeti.prefixSum_eq_sum_castLE i.isLt]
    simpa only [Matrix.mul_apply, submatrix_apply, id_eq, hlast] using hprod
  rw [htrunc, TauCeti.prefixSum_succ i.isLt]
  simp only [Fin.eta, gaussLower_apply_self, one_mul]
  rw [apply_eq_gaussReduced_add_prefixSum A le_rfl h c, gaussReduced_apply_of_le A i.isLt.le]
  abel

/-- If the pivots of the stages `j` with `j + 2 < k` are nonzero, then the leading principal block
of order `k` of `A` is the product of those of `gaussLower A` and `gaussReduced A n`. -/
theorem leadingBlock_eq_gaussLower_mul_gaussReduced (A : Matrix (Fin n) (Fin n) K) (k : ℕ)
    (hk : k ≤ n) (h : ∀ j : Fin n, (j : ℕ) + 2 < k → gaussPivot A j ≠ 0) :
    A.leadingBlock k hk =
      (gaussLower A).leadingBlock k hk * (gaussReduced A n).leadingBlock k hk := by
  rw [← leadingBlock_mul_of_isLowerTriangular (isLowerTriangular_gaussLower A)]
  ext a c
  simp only [leadingBlock_apply]
  exact apply_eq_gaussLower_mul_gaussReduced_apply A (fun j c hcj hj ↦
    gaussReduced_apply_eq_zero_of_gaussPivot_ne_zero A (m := a)
      (fun j' hj' ↦ h j' (by have := a.isLt; omega)) j c hcj
      (by simpa only [Fin.lt_def, Fin.val_castLE] using hj)) _

/-- If the pivots of the stages `j` with `j + 1 < k` are nonzero, then the leading principal block
of order `k` of `gaussReduced A n` is upper triangular. -/
private theorem isUpperTriangular_leadingBlock_gaussReduced (A : Matrix (Fin n) (Fin n) K) (k : ℕ)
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
  mul_eq := (leadingBlock_eq_gaussLower_mul_gaussReduced A k hk fun j hj ↦ h j (by omega)).symm

/-- **Elimination computes the LU factorization.** If elimination without pivoting meets no zero
pivot in its first `n - 1` stages, then `A = gaussLower A * gaussReduced A n` is an LU
factorization. -/
theorem isLU_gaussLower_gaussReduced (A : Matrix (Fin n) (Fin n) K)
    (h : ∀ k : Fin n, (k : ℕ) + 1 < n → gaussPivot A k ≠ 0) :
    IsLU A (gaussLower A) (gaussReduced A n) := by
  simpa only [leadingBlock_self] using isLU_leadingBlock_gaussLower_gaussReduced A n le_rfl h

/-- **Elimination computes an LU factorization exactly when its result is upper triangular.** This
covers zero pivots too: a stage with a zero pivot changes nothing, and the result stays upper
triangular when the column below such a pivot is already zero, as under partial pivoting. -/
theorem isLU_gaussLower_gaussReduced_iff (A : Matrix (Fin n) (Fin n) K) :
    IsLU A (gaussLower A) (gaussReduced A n) ↔ (gaussReduced A n).IsUpperTriangular := by
  refine ⟨IsLU.isUpperTriangular, fun hU ↦ ⟨isLowerTriangular_gaussLower A,
    gaussLower_apply_self A, hU, ?_⟩⟩
  ext i c
  -- `IsUpperTriangular` is `BlockTriangular id`, so `hU` takes the comparison of `id`-images
  exact (apply_eq_gaussLower_mul_gaussReduced_apply A (fun _ _ hcj _ ↦ hU hcj) c).symm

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

/-- The leading minor of order `k + 1` is the leading minor of order `k` times the pivot at
stage `k`, provided all earlier pivots are nonzero. -/
theorem det_leadingBlock_succ_eq_mul_gaussPivot (A : Matrix (Fin n) (Fin n) K) (k : Fin n)
    (h : ∀ i < k, gaussPivot A i ≠ 0) :
    (A.leadingBlock (k + 1) k.isLt).det = (A.leadingBlock k k.isLt.le).det * gaussPivot A k := by
  have hlast : Fin.castLE k.isLt (Fin.last k.val) = k := Fin.ext (by simp)
  rw [det_leadingBlock_eq_prod_gaussPivot A _ _ (fun i hi ↦ h i (by omega)),
    det_leadingBlock_eq_prod_gaussPivot A _ _ (fun i hi ↦ h i (by omega))]
  simp only [Fin.prod_univ_castSucc, Fin.castLE_castSucc, hlast]

/-- If the first `k` pivots are nonzero, the leading block of order `k` is nonsingular.
This includes the full determinant when `k = n`. -/
theorem det_leadingBlock_ne_zero_of_gaussPivot_ne_zero (A : Matrix (Fin n) (Fin n) K)
    (k : ℕ) (hk : k ≤ n) (h : ∀ i : Fin n, (i : ℕ) < k → gaussPivot A i ≠ 0) :
    (A.leadingBlock k hk).det ≠ 0 := by
  rw [det_leadingBlock_eq_prod_gaussPivot A k hk (fun i hi ↦ h i (by omega))]
  exact Finset.prod_ne_zero_iff.2 fun i _ ↦ h _ (by simp)

/-- **Pivot as a ratio of leading minors.** Only the pivots strictly before `k` need to be
nonzero. In particular the numerator may vanish, even at the last stage. -/
theorem gaussPivot_eq_det_leadingBlock_succ_div (A : Matrix (Fin n) (Fin n) K) (k : Fin n)
    (h : ∀ i < k, gaussPivot A i ≠ 0) :
    gaussPivot A k = (A.leadingBlock (k + 1) k.isLt).det / (A.leadingBlock k k.isLt.le).det := by
  rw [det_leadingBlock_succ_eq_mul_gaussPivot A k h]
  have hd := det_leadingBlock_ne_zero_of_gaussPivot_ne_zero A k k.isLt.le
    fun i hi ↦ h i (Fin.lt_def.2 hi)
  exact (mul_div_cancel_left₀ _ hd).symm

/-- If the leading principal minors of the orders `j ≤ m` are nonzero, then the pivots of the
stages `k < m` are nonzero. -/
theorem gaussPivot_ne_zero_of_det_leadingBlock_ne_zero (A : Matrix (Fin n) (Fin n) K) {m : ℕ}
    (h : ∀ j (hj : j ≤ n), j ≤ m → (A.leadingBlock j hj).det ≠ 0) (k : Fin n)
    (hk : (k : ℕ) < m) : gaussPivot A k ≠ 0 := by
  induction k using WellFoundedLT.induction with
  | _ k ih =>
    rw [gaussPivot_eq_det_leadingBlock_succ_div A k (fun i hi ↦ ih i hi (by omega))]
    exact div_ne_zero (h _ _ hk) (h _ _ hk.le)

/-- **Pivots and minors.** Elimination without pivoting meets no zero pivot in its first `n - 1`
stages exactly when the proper leading principal minors, of orders `0, …, n - 1`, are
nonzero. -/
theorem gaussPivot_ne_zero_iff (A : Matrix (Fin n) (Fin n) K) :
    (∀ k : Fin n, (k : ℕ) + 1 < n → gaussPivot A k ≠ 0) ↔
      ∀ k (hk : k < n), (A.leadingBlock k hk.le).det ≠ 0 := by
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · exact det_leadingBlock_ne_zero_of_gaussPivot_ne_zero A k hk.le fun i hi ↦ h i (by omega)
  · exact gaussPivot_ne_zero_of_det_leadingBlock_ne_zero A
      (fun j hj hjm ↦ h j (by omega)) k (m := n - 1) (by omega)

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
  -- the rows `j < k` of the final matrix vanish left of the diagonal
  have hU := gaussReduced_apply_eq_zero_of_gaussPivot_ne_zero A hH
  set L := (gaussLower A).leadingBlock k hk
  set U := (gaussReduced A n).leadingBlock k hk
  have hLU := isLU_leadingBlock_gaussLower_gaussReduced A k hk hH
  -- the multipliers of row `i` and column `j` of the final matrix, on the first `k` indices
  set x : Fin k → K := fun b ↦ gaussLower A i (Fin.castLE hk b)
  set y : Fin k → K := fun b ↦ gaussReduced A n (Fin.castLE hk b) j
  have hrow (a : Fin k) : A i (Fin.castLE hk a) = (x ᵥ* U) a := by
    rw [apply_eq_gaussReduced_add_prefixSum A hi hU, gaussReduced_apply_eq_zero A
      (Fin.lt_def.2 (by simp only [Fin.val_castLE]; omega)) (by simp) (hp _ (by simp)),
      zero_add, TauCeti.prefixSum_eq_sum_castLE hk]
    rw [vecMul_apply_eq_sum]
    simp only [U, x, leadingBlock_apply]
  have hcol (b : Fin k) : A (Fin.castLE hk b) j = (L *ᵥ y) b := by
    -- Restrict the product to its first `k` rows before taking column `j`.
    have hprod := congrArg (fun M ↦ M.col j)
      ((isLowerTriangular_gaussLower A).submatrix_mul (gaussReduced A n)
        (Fin.castLE_injective hk) (Fin.isLowerSet_range_castLE hk) id)
    -- `y` is exactly the restricted column, by its definition.
    have hy : ((gaussReduced A n).submatrix (Fin.castLE hk) id).col j = y := by
      simpa only [y, id_eq, Function.comp_def, col_apply'] using
        col_submatrix_eq_comp (gaussReduced A n) (Fin.castLE hk) id j
    rw [col_mul_eq_mulVec_col, hy, ← leadingBlock_eq_submatrix] at hprod
    have hrestricted : (gaussLower A * gaussReduced A n).col j ∘ Fin.castLE hk = L *ᵥ y := by
      simpa only [col_submatrix_eq_comp, id_eq] using hprod
    rw [apply_eq_gaussLower_mul_gaussReduced_apply A
      (fun j' c hcj hj ↦ hU j' c hcj (by
        rw [Fin.lt_def] at hj; simp only [Fin.val_castLE] at hj; omega)) j]
    simpa only [Function.comp_apply, col_apply] using congrFun hrestricted b
  have hM : U * ((A.leadingBlock k hk)⁻¹ * L) = 1 := by
    apply mul_eq_one_comm.mpr
    rw [Matrix.mul_assoc, hLU.mul_eq, nonsing_inv_mul _ (h k le_rfl).isUnit]
  have hdouble : ∑ a : Fin k, ∑ b : Fin k,
      A i (Fin.castLE hk a) * (A.leadingBlock k hk)⁻¹ a b * A (Fin.castLE hk b) j = x ⬝ᵥ y := by
    simp_rw [hrow, hcol]
    rw [Finset.sum_comm, ← dot_mulVec_eq_sum_sum, ← dotProduct_mulVec]
    simp only [mulVec_mulVec, hM, one_mulVec]
  have hT := apply_eq_gaussReduced_add_prefixSum A hi hU j
  rw [TauCeti.prefixSum_eq_sum_castLE hk, ← dotProduct] at hT
  rw [hdouble]
  exact eq_sub_of_add_eq hT.symm

/-- A stage of elimination whose pivot row vanishes to the left of the pivot column is the
multiplication by a unit lower triangular matrix, so it preserves the determinant. -/
theorem det_gaussStep (A : Matrix (Fin n) (Fin n) K) {k : Fin n} (h : ∀ j < k, A k j = 0) :
    (gaussStep A k).det = A.det := by
  -- the multipliers of the stage, in column `k` below the pivot
  let N : Matrix (Fin n) (Fin n) K := of fun i l ↦ if k < i ∧ l = k then A i k / A k k else 0
  have hN (i j : Fin n) : (N * A) i j = if k < i then A i k / A k k * A k j else 0 := by
    simp only [N, Matrix.mul_apply, of_apply, ite_mul, zero_mul]
    split_ifs with hi <;> simp [hi]
  have hE : gaussStep A k = (1 - N) * A := by
    ext i j
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, hN, gaussStep_apply]
    by_cases hi : k < i
    · by_cases hj : k ≤ j
      · simp only [hi, hj, and_self, ite_true]
      · simp only [hi, hj, and_false, ite_false, ite_true, h j (not_le.1 hj), mul_zero,
          sub_zero]
    · simp [hi]
  have hNt : (1 - N).IsLowerTriangular := by
    intro i l hil
    -- `hil : toDual l < toDual i`, that is, `i < l`
    have hil : i < l := hil
    have hN0 : N i l = 0 := by
      simp only [N, of_apply, ite_eq_right_iff, and_imp]
      rintro hki rfl
      exact absurd (hki.trans hil) (lt_irrefl _)
    rw [Matrix.sub_apply, one_apply_ne hil.ne, hN0, sub_zero]
  have hNd (i : Fin n) : N i i = 0 := by
    simp only [N, of_apply, ite_eq_right_iff, and_imp]
    rintro hki rfl
    exact absurd hki (lt_irrefl _)
  rw [hE, det_mul, det_of_isLowerTriangular _ hNt]
  simp [hNd]

/-- While the pivots of the stages `j` with `j + 1 < m` are nonzero, elimination preserves the
determinant: `det (gaussReduced A m) = det A`. -/
theorem det_gaussReduced (A : Matrix (Fin n) (Fin n) K) {m : ℕ}
    (h : ∀ j : Fin n, (j : ℕ) + 1 < m → gaussPivot A j ≠ 0) : (gaussReduced A m).det = A.det := by
  induction m with
  | zero => rw [gaussReduced_zero]
  | succ m ih =>
    rw [← ih fun j hj ↦ h j (by omega)]
    rcases lt_or_ge m n with hm | hm
    · rw [gaussReduced_succ A hm]
      exact det_gaussStep _ fun j hj ↦ gaussReduced_apply_eq_zero A hj (Fin.lt_def.1 hj)
        (h j (by have := Fin.lt_def.1 hj; simp only at this; omega))
    · rw [gaussReduced_succ_of_le A hm]

/-! ### Symmetric matrices: the `LDLᵀ` factorization and completing the square -/

/-- **The `LDLᵀ` factorization.** If `A` is symmetric and elimination without pivoting leaves
an upper triangular matrix `gaussReduced A n`, then `A = L * D * Lᵀ` for the multipliers
`L = gaussLower A` and the diagonal matrix `D` of the pivots. Zero pivots are allowed; the
hypothesis holds in particular when the first `n - 1` pivots are nonzero, see
`Matrix.isLU_gaussLower_gaussReduced`. -/
theorem gaussLower_mul_diagonal_gaussPivot_mul_transpose (A : Matrix (Fin n) (Fin n) K)
    (hA : A.IsSymm) (hU : (gaussReduced A n).IsUpperTriangular) :
    gaussLower A * diagonal (gaussPivot A) * (gaussLower A)ᵀ = A := by
  have hLU := (isLU_gaussLower_gaussReduced_iff A).2 hU
  have hdiag : (gaussReduced A n).diag = gaussPivot A :=
    funext fun i ↦ gaussReduced_apply_self A i.isLt.le
  rw [Matrix.mul_assoc, ← hdiag, ← hLU.right_eq_diagonal_mul_transpose hA, hLU.mul_eq]

/-- **Completing the square.** If `A` is symmetric and elimination without pivoting leaves an
upper triangular matrix `gaussReduced A n`, then the quadratic form of `A` is a weighted sum of
squares, `xᵀ A x = ∑ᵢ pᵢ (xᵢ + ∑_{j > i} lⱼᵢ xⱼ)²`, with the pivots `pᵢ = gaussPivot A i` as
weights and the multipliers `lⱼᵢ = gaussLower A j i`. Zero pivots are allowed; the hypothesis
holds in particular when the first `n - 1` pivots are nonzero, see
`Matrix.isLU_gaussLower_gaussReduced`. -/
theorem dotProduct_mulVec_eq_sum_gaussPivot_mul_sq (A : Matrix (Fin n) (Fin n) K)
    (hA : A.IsSymm) (hU : (gaussReduced A n).IsUpperTriangular) (x : Fin n → K) :
    x ⬝ᵥ A *ᵥ x =
      ∑ i, gaussPivot A i * (x i + ∑ j ∈ Finset.Ioi i, gaussLower A j i * x j) ^ 2 := by
  -- The vector `Lᵀ x` has the entries `xᵢ + ∑_{j > i} lⱼᵢ xⱼ`, since `L` is unit lower triangular.
  have hw (i : Fin n) :
      ((gaussLower A)ᵀ *ᵥ x) i = x i + ∑ j ∈ Finset.Ioi i, gaussLower A j i * x j := by
    rw [mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ (Finset.Ici i)) fun j _ hj ↦ ?_,
      ← Finset.add_sum_Ioi_eq_sum_Ici]
    · simp only [transpose_apply, gaussLower_apply_self, one_mul]
    · rw [transpose_apply, isLowerTriangular_gaussLower A
        (toDual_lt_toDual.mpr (not_le.mp (Finset.mem_Ici.not.mp hj))), zero_mul]
  have h := dotProduct_transpose_mul_mul_mulVec (gaussLower A)ᵀ (diagonal (gaussPivot A))
    (gaussLower A)ᵀ x x
  rw [transpose_transpose, gaussLower_mul_diagonal_gaussPivot_mul_transpose A hA hU] at h
  rw [h, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVec_diagonal, hw]
  ring

end Field

end Matrix
