/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GrowthFactor
public import TauCeti.LinearAlgebra.Matrix.PartialPivoting

/-!
# Growth of the entries under partial pivoting

Partial pivoting keeps the multipliers of Gaussian elimination at modulus at most one, so a stage
adds to a row at most the modulus of the pivot row, and the entries at most double. This file
proves the resulting exponential bounds for a run `B 0 = A, B 1, …, B n` of partial pivoting on a
matrix of order `n`.

* After `k` stages the largest entry is at most `2 ^ min k (n - 1)` times that of `A`, since the
  last stage has no rows below the pivot, and the growth factor is at most `2 ^ (n - 1)`.
* The entries of row `i` of the upper triangular factor `B n` are bounded by `2 ^ i` times the
  largest modulus in the same column of the rows up to `i` of the permuted matrix `P A`.

Both come from one bound on elimination without pivoting: if all multipliers have modulus at most
`τ`, then the entry `(i, j)` after `m` stages is at most `(1 + τ) ^ min m i` times the largest
modulus of the entries `(l, j)` of `A` with `l ≤ i`. With `τ > 1` it covers threshold pivoting.

For a matrix that is diagonally dominant by columns, in the weak sense, the multipliers of
elimination without pivoting already have modulus at most one, and partial pivoting with the
smallest-index tie rule makes no interchange.

## Main results

* `Matrix.nnnorm_gaussReduced_apply_le_one_add_pow_mul`: the bound for multipliers of modulus at
  most `τ`.
* `Matrix.IsPartialPivotRun.growthFactor_le_two_pow`: the stage bound and the growth factor bound
  `2 ^ (n - 1)` of partial pivoting.
* `Matrix.IsPartialPivotRun.nnnorm_le_two_pow_mul`: the row bound for the factor `U = B n`.
* `Matrix.noInterchange_of_diagDominant_cols`: for a matrix diagonally dominant by columns the
  multipliers have modulus at most one, and partial pivoting with the smallest-index tie rule makes
  no interchange.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, SIAM, 1996, §9.3, p. 177, and
  Theorem 9.8, p. 181.
* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Lecture 22, p. 165.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 3rd ed., Johns Hopkins University Press,
  1996, Theorem 3.4.3, p. 120.
-/

public section

open scoped NNReal

namespace Matrix

open TauCeti (pivotPerm IsSmallestPivotIndex isSmallestPivotIndex_iff)

variable {𝕜 : Type*} [NormedDivisionRing 𝕜] {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}

/-- **Growth with bounded multipliers.** If the multipliers of elimination without pivoting on `A`
have modulus at most `τ`, then after `m` stages the entry `(i, j)` has modulus at most
`(1 + τ) ^ min m i` times the largest modulus of the entries of column `j` of `A` in the rows up
to `i`. -/
theorem nnnorm_gaussReduced_apply_le_one_add_pow_mul {τ : ℝ≥0}
    (h : ∀ i j, j < i → ‖gaussLower A i j‖₊ ≤ τ) (m : ℕ) (i j : Fin n) :
    ‖gaussReduced A m i j‖₊ ≤
      (1 + τ) ^ min m i * (Finset.univ.filter (· ≤ i)).sup fun l ↦ ‖A l j‖₊ := by
  induction m generalizing i with
  | zero =>
    rw [gaussReduced_zero, Nat.zero_min, pow_zero, one_mul]
    exact Finset.le_sup (f := fun l ↦ ‖A l j‖₊) (by simp)
  | succ m ih =>
    rcases le_or_gt (i : ℕ) m with him | hmi
    · -- row `i` is final after `i` stages
      rw [gaussReduced_succ_apply_of_le A him, min_eq_right (him.trans m.le_succ)]
      simpa only [min_eq_right him] using ih i
    -- the stage adds to row `i` at most `τ` times the pivot row
    let k : Fin n := ⟨m, hmi.trans i.isLt⟩
    have hki : k < i := Fin.lt_def.2 hmi
    have hmul : ‖gaussReduced A m i k / gaussReduced A m k k‖₊ ≤ τ := by
      rw [gaussReduced_apply_self A (i := k) le_rfl]
      simpa only [gaussLower_apply_of_lt A hki] using h i k hki
    have hstep : ‖gaussReduced A (m + 1) i j‖₊ ≤
        ‖gaussReduced A m i j‖₊ + τ * ‖gaussReduced A m k j‖₊ := by
      have hle : ‖gaussStep (gaussReduced A m) k i j‖₊ ≤ ‖gaussReduced A m i j‖₊ +
          ‖gaussReduced A m i k / gaussReduced A m k k‖₊ * ‖gaussReduced A m k j‖₊ :=
        mod_cast norm_gaussStep_apply_le (gaussReduced A m) k i j
      rw [gaussReduced_succ A k.isLt]
      exact hle.trans (by gcongr)
    have hk := ih k
    have hi := ih i
    rw [min_eq_left hmi.le] at hi
    rw [min_eq_left (le_refl m)] at hk
    rw [min_eq_left (Nat.succ_le_of_lt hmi)]
    set S : Fin n → ℝ≥0 := fun r ↦ (Finset.univ.filter (· ≤ r)).sup fun l ↦ ‖A l j‖₊
    have hS : S k ≤ S i :=
      Finset.sup_mono (Finset.monotone_filter_right _ fun _ _ hl ↦ le_trans hl hki.le)
    calc ‖gaussReduced A (m + 1) i j‖₊
        ≤ (1 + τ) ^ m * S i + τ * ((1 + τ) ^ m * S i) := by
          refine hstep.trans (add_le_add hi ?_)
          gcongr
          exact hk.trans (by gcongr)
      _ = (1 + τ) ^ (m + 1) * S i := by ring

variable {p : Fin n → Fin n} {B : Fin (n + 1) → Matrix (Fin n) (Fin n) 𝕜}

/-- The bound for elimination on `P A` with partial pivoting: after `m` stages, the entry `(i, j)`
has modulus at most `2 ^ min m i` times the largest modulus of the entries of column `j` of `P A`
in the rows up to `i`. -/
theorem IsPartialPivotRun.nnnorm_gaussReduced_submatrix_apply_le (h : IsPartialPivotRun A p B)
    (m : ℕ) (i j : Fin n) :
    ‖gaussReduced (A.submatrix (pivotPerm p 0) id) m i j‖₊ ≤
      2 ^ min m i * (Finset.univ.filter (· ≤ i)).sup fun l ↦ ‖A (pivotPerm p 0 l) j‖₊ := by
  simpa only [one_add_one_eq_two, submatrix_apply, id_eq] using
    nnnorm_gaussReduced_apply_le_one_add_pow_mul (τ := 1)
      (fun i j _ ↦ h.norm_gaussLower_le_one i j) m i j

/-- **The exponential bound for partial pivoting.** After `k` stages of partial pivoting on a
matrix `A` of order `n`, the largest entry is at most `2 ^ min k (n - 1)` times that of `A`, and the
growth factor is at most `2 ^ (n - 1)`. -/
theorem IsPartialPivotRun.growthFactor_le_two_pow (h : IsPartialPivotRun A p B) :
    (∀ k : Fin (n + 1), entryMax (B k) ≤ 2 ^ min (k : ℕ) (n - 1) * entryMax A) ∧
      growthFactor A B ≤ 2 ^ (n - 1) := by
  have hstage (k : Fin (n + 1)) : entryMax (B k) ≤ 2 ^ min (k : ℕ) (n - 1) * entryMax A := by
    rw [← entryMax_submatrix (B k) (pivotPerm p k).surjective Function.surjective_id,
      ← h.gaussReduced_submatrix k]
    refine entryMax_le_iff.2 fun i j ↦
      (h.nnnorm_gaussReduced_submatrix_apply_le k i j).trans ?_
    gcongr
    · exact one_le_two
    · omega
    · exact Finset.sup_le fun l _ ↦ nnNorm_le_entryMax A _ j
  refine ⟨hstage, growthFactor_le fun k ↦ (hstage k).trans ?_⟩
  gcongr
  · exact one_le_two
  · exact min_le_right _ _

/-- **The row bound for partial pivoting.** The entries of row `i` (counted from `0`) of the upper
triangular factor `U = B n` are bounded by `2 ^ i` times the largest modulus in the same column of
the rows up to `i` of the permuted matrix `P A`. -/
theorem IsPartialPivotRun.nnnorm_le_two_pow_mul (h : IsPartialPivotRun A p B) (i j : Fin n) :
    ‖B (Fin.last n) i j‖₊ ≤
      2 ^ (i : ℕ) * (Finset.univ.filter (· ≤ i)).sup fun k ↦ ‖A (pivotPerm p 0 k) j‖₊ := by
  simpa only [h.gaussReduced_submatrix_eq_last, min_eq_right i.isLt.le] using
    h.nnnorm_gaussReduced_submatrix_apply_le n i j

/-- As long as a run of partial pivoting makes no interchange, its matrices are those of elimination
without pivoting. -/
theorem IsPartialPivotRun.eq_gaussReduced (h : IsPartialPivotRun A p B) (k : Fin (n + 1))
    (hp : ∀ j : Fin n, (j : ℕ) < k → p j = j) : B k = gaussReduced A k := by
  induction k using Fin.induction with
  | zero => rw [h.apply_zero, Fin.val_zero, gaussReduced_zero]
  | succ k ih =>
    rw [h.apply_succ, hp k (by simp), Equiv.swap_self, Equiv.coe_refl, submatrix_id_id,
      ih fun j hj ↦ hp j (hj.trans (by simp)), Fin.val_succ, gaussReduced_succ A k.isLt]
    simp only [Fin.val_castSucc, Fin.eta]

/-- **No interchanges for dominance by columns.** For a matrix diagonally dominant by columns, in
the weak sense, the multipliers of elimination without pivoting have modulus at most one, and
partial pivoting with the smallest-index tie rule makes no interchange. -/
theorem noInterchange_of_diagDominant_cols
    (hcol : ∀ j, ∑ i ∈ Finset.univ.erase j, ‖A i j‖ ≤ ‖A j j‖) :
    (∀ i j, ‖gaussLower A i j‖ ≤ 1) ∧
      ∀ (p : Fin n → Fin n) (B : Fin (n + 1) → Matrix (Fin n) (Fin n) 𝕜),
        IsPartialPivotRun A p B → IsSmallestPivotIndex p B → ∀ k, p k = k := by
  -- the pivot of every stage dominates its column in the trailing part
  have hpivot (k i : Fin n) (hki : k ≤ i) : ‖gaussReduced A k i k‖ ≤ ‖gaussReduced A k k k‖ := by
    rcases eq_or_ne i k with rfl | hik
    · exact le_rfl
    refine le_trans ?_ ((growthFactor_le_two_of_diagDominant A).2.1 hcol k k le_rfl)
    exact Finset.single_le_sum (f := fun i ↦ ‖gaussReduced A k i k‖) (fun _ _ ↦ norm_nonneg _)
      (by simpa [hik] using hki)
  refine ⟨norm_gaussLower_le_one fun k i hki ↦ ?_, fun p B h hB k ↦ ?_⟩
  · simpa only [gaussPivot_def] using hpivot k i hki
  induction k using WellFoundedLT.induction with
  | _ k ih =>
    have hBk : B k.castSucc = gaussReduced A k := h.eq_gaussReduced k.castSucc ih
    by_contra hne
    have hlt := isSmallestPivotIndex_iff.1 hB k k le_rfl ((h.le_pivot k).lt_of_ne' hne)
    rw [hBk] at hlt
    exact hlt.not_ge (hpivot k _ (h.le_pivot k))

end Matrix
