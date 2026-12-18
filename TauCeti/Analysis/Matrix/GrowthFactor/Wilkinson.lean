/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Analysis.Matrix.GrowthFactor
public import TauCeti.LinearAlgebra.Matrix.PartialPivoting

/-!
# Wilkinson's matrix: growth `2 ^ (n - 1)` under partial pivoting

Wilkinson's matrix of order `n` has `1` on the diagonal and in the last column, `-1` below the
diagonal and `0` elsewhere. On this matrix, Gaussian elimination with partial pivoting and the
smallest-index tie rule makes no interchange: before stage `k`, the pivot is `1` and every entry
below it in column `k` is `-1`, so all candidates tie and the current row is kept. Each stage adds
row `k` to the rows below it, which clears column `k` below the diagonal and doubles the last
column below row `k`. After `k` stages the last column is `2 ^ min i k` in row `i`, so the final
upper triangular factor has last column `1, 2, 4, …, 2 ^ (n - 1)`, and the growth factor is
`2 ^ (n - 1)`: the bound `2 ^ (n - 1)` for the growth factor of partial pivoting is attained.

With the largest-index tie rule the run interchanges rows (for `n = 3` it swaps the rows `0` and
`2` and the growth factor is `2`), so the tie rule is needed for `n ≥ 3`.

## Main definitions

* `Matrix.wilkinsonMatrix n`: Wilkinson's matrix of order `n`.

## Main results

* `Matrix.wilkinsonMatrix_growthFactor`: with the smallest-index tie rule, partial pivoting on
  `wilkinsonMatrix n`, `n ≥ 1`, makes no interchange, the last column of the final matrix is
  `1, 2, …, 2 ^ (n - 1)`, and the growth factor is `2 ^ (n - 1)`.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, SIAM, 1996, §9.3, p. 177.
* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Lecture 22, (22.4),
  pp. 165–166.
-/

public section

open scoped NNReal

namespace Matrix

open TauCeti (IsSmallestPivotIndex)

/-- Wilkinson's matrix of order `n`: `1` on the diagonal and in the last column, `-1` below the
diagonal, and `0` elsewhere. -/
def wilkinsonMatrix {R : Type*} [Zero R] [One R] [Neg R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  of fun i j ↦ if i = j ∨ (j : ℕ) + 1 = n then 1 else if j < i then -1 else 0

/-- The entries of Wilkinson's matrix. -/
theorem wilkinsonMatrix_apply {R : Type*} [Zero R] [One R] [Neg R] (n : ℕ) (i j : Fin n) :
    wilkinsonMatrix n i j = if i = j ∨ (j : ℕ) + 1 = n then (1 : R) else if j < i then -1 else 0 :=
  (rfl)

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The matrix of a partial pivoting run on Wilkinson's matrix before stage `k`: the columns
`j < k` are cleared below the diagonal, the other columns are those of Wilkinson's matrix, except
that the last column is `2 ^ min i k` in row `i`. -/
private def wilkinsonStage (n k : ℕ) : Matrix (Fin n) (Fin n) 𝕜 :=
  of fun i j ↦ if (j : ℕ) + 1 = n then 2 ^ min (i : ℕ) k else if i = j then 1 else
    if j < i ∧ k ≤ (j : ℕ) then -1 else 0

private theorem wilkinsonStage_apply (k : ℕ) (i j : Fin n) :
    (wilkinsonStage n k : Matrix (Fin n) (Fin n) 𝕜) i j =
      if (j : ℕ) + 1 = n then 2 ^ min (i : ℕ) k else if i = j then 1 else
        if j < i ∧ k ≤ (j : ℕ) then -1 else 0 :=
  (rfl)

private theorem wilkinsonStage_zero :
    (wilkinsonStage n 0 : Matrix (Fin n) (Fin n) 𝕜) = wilkinsonMatrix n := by
  ext i j
  rw [wilkinsonStage_apply, wilkinsonMatrix_apply]
  by_cases hj : (j : ℕ) + 1 = n
  · simp [hj]
  · by_cases hij : i = j <;> simp [hj, hij]

/-- One stage of elimination at `k` on the matrix before stage `k` gives the matrix before stage
`k + 1`: row `k` is added to the rows below it. -/
private theorem gaussStep_wilkinsonStage (k : Fin n) :
    gaussStep (wilkinsonStage n k : Matrix (Fin n) (Fin n) 𝕜) k = wilkinsonStage n (k + 1) := by
  ext i j
  rcases le_or_gt i k with hik | hki
  · rw [gaussStep_apply_of_le _ hik, wilkinsonStage_apply, wilkinsonStage_apply]
    have : min (i : ℕ) k = min (i : ℕ) (k + 1) := by omega
    rw [this]
    congr 2
    simp only [Fin.lt_def, Fin.le_def] at hik ⊢
    split_ifs <;> first | rfl | omega
  rcases lt_or_ge j k with hjk | hkj
  · rw [gaussStep_apply_of_lt _ hjk, wilkinsonStage_apply, wilkinsonStage_apply]
    simp only [Fin.lt_def] at hki hjk
    have hjn : ¬ (j : ℕ) + 1 = n := by omega
    have hij : i ≠ j := fun h ↦ by rw [h] at hki; omega
    simp only [hjn, hij, ↓reduceIte]
    split_ifs <;> first | rfl | omega
  rw [gaussStep_apply_of_lt_of_le _ hki hkj]
  simp only [Fin.lt_def, Fin.le_def] at hki hkj
  have hkn : ¬ (k : ℕ) + 1 = n := by omega
  have hpiv : (wilkinsonStage n k : Matrix (Fin n) (Fin n) 𝕜) k k = 1 := by
    simp [wilkinsonStage_apply, hkn]
  have hmul : (wilkinsonStage n k : Matrix (Fin n) (Fin n) 𝕜) i k = -1 := by
    have hik : i ≠ k := fun h ↦ by rw [h] at hki; omega
    simp [wilkinsonStage_apply, hkn, hik, Fin.lt_def.2 hki]
  rw [hpiv, hmul, div_one, neg_one_mul, sub_neg_eq_add, wilkinsonStage_apply, wilkinsonStage_apply,
    wilkinsonStage_apply]
  by_cases hjn : (j : ℕ) + 1 = n
  · simp only [hjn, ↓reduceIte]
    rw [min_eq_right (by omega), min_self, min_eq_right (by omega), pow_succ, mul_two]
  simp only [hjn, ↓reduceIte, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | omega | simp

/-- Before stage `k`, the pivot candidates in column `k` all have modulus `1`, so with the
smallest-index tie rule the pivot row of stage `k` is row `k`. -/
private theorem pivot_eq_self_of_wilkinsonStage {p : Fin n → Fin n}
    {B : Fin (n + 1) → Matrix (Fin n) (Fin n) 𝕜} (hp : ∀ k, k ≤ p k)
    (hs : IsSmallestPivotIndex p B) (k : Fin n) (hk : B k.castSucc = wilkinsonStage n k) :
    p k = k := by
  by_contra hne
  have hlt : k < p k := lt_of_le_of_ne (hp k) (Ne.symm hne)
  have h := TauCeti.isSmallestPivotIndex_iff.1 hs k k le_rfl hlt
  have hkn : ¬ (k : ℕ) + 1 = n := by have := (p k).isLt; rw [Fin.lt_def] at hlt; omega
  have hne' : p k ≠ k := hne
  simp [hk, wilkinsonStage_apply, hkn, hne', hlt] at h

/-- The matrices of a run with the smallest-index tie rule on Wilkinson's matrix are the stage
matrices. -/
private theorem apply_eq_wilkinsonStage {p : Fin n → Fin n}
    {B : Fin (n + 1) → Matrix (Fin n) (Fin n) 𝕜} (h : IsPartialPivotRun (wilkinsonMatrix n) p B)
    (hs : IsSmallestPivotIndex p B) (m : Fin (n + 1)) : B m = wilkinsonStage n m := by
  induction m using Fin.induction with
  | zero => rw [h.apply_zero, Fin.val_zero, wilkinsonStage_zero]
  | succ k ih =>
    rw [h.apply_succ, pivot_eq_self_of_wilkinsonStage h.le_pivot hs k ih, Equiv.swap_self,
      Equiv.coe_refl, submatrix_id_id, ih, Fin.val_castSucc, gaussStep_wilkinsonStage,
      Fin.val_succ]

/-- Every entry of a stage matrix has modulus at most `2 ^ (n - 1)`. -/
private theorem entryMax_wilkinsonStage_le (k : ℕ) :
    entryMax (wilkinsonStage n k : Matrix (Fin n) (Fin n) 𝕜) ≤ 2 ^ (n - 1) := by
  refine entryMax_le_iff.2 fun i j ↦ ?_
  have h1 : (1 : ℝ) ≤ 2 ^ (n - 1) := one_le_pow₀ one_le_two
  rw [← NNReal.coe_le_coe, coe_nnNorm, wilkinsonStage_apply, NNReal.coe_pow, NNReal.coe_ofNat]
  split_ifs
  · rw [norm_pow, RCLike.norm_ofNat]
    exact pow_le_pow_right₀ one_le_two (by omega)
  · simpa using h1
  · simpa using h1
  · simp

/-- **Wilkinson's matrix attains the growth bound `2 ^ (n - 1)`.** With the smallest-index tie
rule, partial pivoting on Wilkinson's matrix of order `n ≥ 1` makes no interchange, the last
column of the final upper triangular matrix is `1, 2, 4, …, 2 ^ (n - 1)`, and the growth factor
is `2 ^ (n - 1)`. -/
theorem wilkinsonMatrix_growthFactor (hn : 0 < n) {p : Fin n → Fin n}
    {B : Fin (n + 1) → Matrix (Fin n) (Fin n) 𝕜}
    (h : IsPartialPivotRun (wilkinsonMatrix n) p B) (hs : IsSmallestPivotIndex p B) :
    (∀ k, p k = k) ∧ (∀ i : Fin n, B (Fin.last n) i ⟨n - 1, by omega⟩ = 2 ^ (i : ℕ)) ∧
      growthFactor (wilkinsonMatrix n) B = 2 ^ (n - 1) := by
  have hB := apply_eq_wilkinsonStage h hs
  have hcol : n - 1 + 1 = n := by omega
  refine ⟨fun k ↦ pivot_eq_self_of_wilkinsonStage h.le_pivot hs k (hB _), fun i ↦ ?_, ?_⟩
  · simp [hB, wilkinsonStage_apply, hcol]
  -- `entryMax` of Wilkinson's matrix is `1`, the diagonal entry
  have hA : entryMax (wilkinsonMatrix n : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
    refine le_antisymm (entryMax_le_iff.2 fun i j ↦ ?_) ?_
    · rw [wilkinsonMatrix_apply]
      split_ifs <;> simp
    · simpa [wilkinsonMatrix_apply] using nnNorm_le_entryMax
        (wilkinsonMatrix n : Matrix (Fin n) (Fin n) 𝕜) ⟨0, hn⟩ ⟨0, hn⟩
  -- the largest entry of the final matrix is its last diagonal entry `2 ^ (n - 1)`
  have hlast : (2 : ℝ≥0) ^ (n - 1) ≤ entryMax (B (Fin.last n)) := by
    refine le_of_eq_of_le ?_
      (nnNorm_le_entryMax (B (Fin.last n)) ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩)
    simp [hB, wilkinsonStage_apply, hcol]
  rw [growthFactor_def, hA, div_one]
  exact le_antisymm (Finset.sup_le fun k _ ↦ hB k ▸ entryMax_wilkinsonStage_le k)
    (hlast.trans (Finset.le_sup (f := fun k ↦ entryMax (B k)) (Finset.mem_univ _)))

end Matrix
