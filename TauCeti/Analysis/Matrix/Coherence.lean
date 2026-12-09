/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.DesignCol

import TauCeti.LinearAlgebra.Matrix.Trace.Square

/-!
# Coherence of a matrix and the Welch bound

The coherence of a matrix `A : Matrix m ι ℝ` is the largest absolute inner product
`μ = max_{j ≠ k} |⟪a_j, a_k⟫|` of two distinct columns, and its `ℓ¹`-coherence function is
`μ₁(s) = max_i max_{S ∌ i, |S| ≤ s} ∑_{j ∈ S} |⟪a_i, a_j⟫|`. For unit columns a small coherence
makes every small set of columns nearly orthonormal, which is how coherence enters sparse
recovery; the Welch bound limits how small the coherence of `N` unit vectors in `ℝᵐ` can be.

## Main definitions

* `Matrix.coherence A`: the coherence of the columns of `A`.
* `Matrix.coherenceFunction A s`: the `ℓ¹`-coherence function of the columns of `A`.

## Main results

* `Matrix.abs_inner_designCol_le_coherence`, `Matrix.coherence_le_iff`,
  `Matrix.sum_abs_inner_designCol_le_coherenceFunction`, `Matrix.coherenceFunction_le_iff`: the
  two numbers as least upper bounds.
* `Matrix.coherence_le_coherenceFunction`, `Matrix.coherenceFunction_le_mul_coherence`:
  `μ ≤ μ₁(s)` for `s ≥ 1`, and `μ₁(s) ≤ s μ`.
* `Matrix.card_le_card_mul_one_add_coherence_sq`, `Matrix.welch_bound`: the Welch bound
  `N ≤ m (1 + (N - 1) μ²)`, that is `μ² ≥ (N - m) / (m (N - 1))`, for `N` unit columns in `ℝᵐ`.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Applied and
  Numerical Harmonic Analysis, Birkhäuser, 2013, Definitions 5.1 and 5.2, p. 111, (5.2), p. 112,
  and Theorem 5.7, p. 114.
* L. R. Welch, *Lower bounds on the maximum cross correlation of signals*, IEEE Transactions on
  Information Theory 20 (1974), 397–399.
-/

public section

noncomputable section

open Finset
open scoped RealInnerProductSpace Matrix NNReal

namespace Matrix

variable {m ι : Type*} [Fintype m] [Fintype ι]

/-- The coherence `μ = max_{j ≠ k} |⟪a_j, a_k⟫|` of the columns of `A`; `0` when there are fewer
than two columns. The columns are not required to be normalized. -/
def coherence (A : Matrix m ι ℝ) : ℝ :=
  ((univ : Finset ι).offDiag.sup fun p ↦ ‖⟪A.designCol p.1, A.designCol p.2⟫‖₊ : ℝ≥0)

/-- The coherence is the supremum over the off-diagonal pairs of the norms of the inner products
of the columns. -/
theorem coherence_def (A : Matrix m ι ℝ) : A.coherence =
    ((univ : Finset ι).offDiag.sup fun p ↦ ‖⟪A.designCol p.1, A.designCol p.2⟫‖₊ : ℝ≥0) := (rfl)

/-- The coherence is nonnegative. -/
theorem coherence_nonneg (A : Matrix m ι ℝ) : 0 ≤ A.coherence := NNReal.coe_nonneg _

/-- The inner product of two distinct columns is at most the coherence in absolute value. -/
theorem abs_inner_designCol_le_coherence (A : Matrix m ι ℝ) {j k : ι} (hjk : j ≠ k) :
    |⟪A.designCol j, A.designCol k⟫| ≤ A.coherence := by
  have h := Finset.le_sup (b := (j, k))
    (f := fun p : ι × ι ↦ ‖⟪A.designCol p.1, A.designCol p.2⟫‖₊)
    (mem_offDiag.mpr ⟨mem_univ j, mem_univ k, hjk⟩)
  rw [coherence_def]
  simpa only [coe_nnNorm, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr h

/-- The coherence is at most `c ≥ 0` exactly when the inner products of distinct columns are at
most `c` in absolute value. -/
theorem coherence_le_iff (A : Matrix m ι ℝ) {c : ℝ} (hc : 0 ≤ c) :
    A.coherence ≤ c ↔ ∀ j k, j ≠ k → |⟪A.designCol j, A.designCol k⟫| ≤ c := by
  refine ⟨fun h j k hjk ↦ (A.abs_inner_designCol_le_coherence hjk).trans h, fun h ↦ ?_⟩
  lift c to ℝ≥0 using hc
  rw [coherence_def, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro p hp
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  exact h p.1 p.2 (mem_offDiag.mp hp).2.2

/-- A matrix with at most one column has coherence `0`. -/
@[simp]
theorem coherence_of_subsingleton [Subsingleton ι] (A : Matrix m ι ℝ) : A.coherence = 0 :=
  le_antisymm ((A.coherence_le_iff le_rfl).mpr fun j k hjk ↦ absurd (Subsingleton.elim j k) hjk)
    A.coherence_nonneg

variable [DecidableEq ι]

/-- The `ℓ¹`-coherence function `μ₁(s) = max_i max_{S ∌ i, |S| ≤ s} ∑_{j ∈ S} |⟪a_i, a_j⟫|` of the
columns of `A`. With `|S| = s` in place of `|S| ≤ s` this is the same number for
`s ≤ card ι - 1`. -/
def coherenceFunction (A : Matrix m ι ℝ) (s : ℕ) : ℝ :=
  ((univ : Finset ι).sup fun i ↦
    (((univ.erase i).powerset.filter fun S ↦ S.card ≤ s).sup fun S ↦
      ∑ j ∈ S, ‖⟪A.designCol i, A.designCol j⟫‖₊) : ℝ≥0)

/-- The `ℓ¹`-coherence function is the supremum over columns `i` and sets `S` of at most `s` other
columns of the sums of the norms of the inner products. -/
theorem coherenceFunction_def (A : Matrix m ι ℝ) (s : ℕ) : A.coherenceFunction s =
    ((univ : Finset ι).sup fun i ↦
      (((univ.erase i).powerset.filter fun S ↦ S.card ≤ s).sup fun S ↦
        ∑ j ∈ S, ‖⟪A.designCol i, A.designCol j⟫‖₊) : ℝ≥0) := (rfl)

/-- The `ℓ¹`-coherence function is nonnegative. -/
theorem coherenceFunction_nonneg (A : Matrix m ι ℝ) (s : ℕ) : 0 ≤ A.coherenceFunction s :=
  NNReal.coe_nonneg _

/-- The absolute inner products of a column with at most `s` other columns sum to at most
`μ₁(s)`. -/
theorem sum_abs_inner_designCol_le_coherenceFunction (A : Matrix m ι ℝ) {s : ℕ} {i : ι}
    {S : Finset ι} (hi : i ∉ S) (hS : S.card ≤ s) :
    ∑ j ∈ S, |⟪A.designCol i, A.designCol j⟫| ≤ A.coherenceFunction s := by
  have hmem : S ∈ (univ.erase i).powerset.filter fun S ↦ S.card ≤ s :=
    mem_filter.mpr ⟨mem_powerset.mpr fun j hj ↦
      mem_erase.mpr ⟨fun h ↦ hi (h ▸ hj), mem_univ j⟩, hS⟩
  have h1 := Finset.le_sup (f := fun S ↦ ∑ j ∈ S, ‖⟪A.designCol i, A.designCol j⟫‖₊) hmem
  have h2 := Finset.le_sup (f := fun i ↦
    ((univ.erase i).powerset.filter fun S ↦ S.card ≤ s).sup fun S ↦
      ∑ j ∈ S, ‖⟪A.designCol i, A.designCol j⟫‖₊) (mem_univ i)
  have h := NNReal.coe_le_coe.mpr (h1.trans h2)
  rw [coherenceFunction_def]
  simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using h

/-- `μ₁(s) ≤ c` for `c ≥ 0` exactly when the absolute inner products of every column with every
set of at most `s` other columns sum to at most `c`. -/
theorem coherenceFunction_le_iff (A : Matrix m ι ℝ) (s : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    A.coherenceFunction s ≤ c ↔ ∀ (i : ι) (S : Finset ι), i ∉ S → S.card ≤ s →
      ∑ j ∈ S, |⟪A.designCol i, A.designCol j⟫| ≤ c := by
  refine ⟨fun h i S hi hS ↦ (A.sum_abs_inner_designCol_le_coherenceFunction hi hS).trans h,
    fun h ↦ ?_⟩
  lift c to ℝ≥0 using hc
  rw [coherenceFunction_def, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine fun i _ ↦ Finset.sup_le fun S hS ↦ ?_
  rw [mem_filter, mem_powerset] at hS
  rw [← NNReal.coe_le_coe]
  simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using
    h i S (fun hi ↦ (mem_erase.mp (hS.1 hi)).1 rfl) hS.2

/-- The `ℓ¹`-coherence function is monotone in `s`. -/
theorem coherenceFunction_mono (A : Matrix m ι ℝ) {s t : ℕ} (h : s ≤ t) :
    A.coherenceFunction s ≤ A.coherenceFunction t :=
  (A.coherenceFunction_le_iff s (A.coherenceFunction_nonneg t)).mpr fun _ _ hi hS ↦
    A.sum_abs_inner_designCol_le_coherenceFunction hi (hS.trans h)

/-- `μ₁(0) = 0`. -/
@[simp]
theorem coherenceFunction_zero (A : Matrix m ι ℝ) : A.coherenceFunction 0 = 0 :=
  le_antisymm ((A.coherenceFunction_le_iff 0 le_rfl).mpr fun i S _ hS ↦ by
    rw [card_eq_zero.mp (Nat.le_zero.mp hS), sum_empty]) (A.coherenceFunction_nonneg 0)

/-- `μ ≤ μ₁(s)` for `s ≥ 1`: a single other column is an admissible set. -/
theorem coherence_le_coherenceFunction (A : Matrix m ι ℝ) {s : ℕ} (hs : 1 ≤ s) :
    A.coherence ≤ A.coherenceFunction s :=
  (A.coherence_le_iff (A.coherenceFunction_nonneg s)).mpr fun j k hjk ↦ by
    simpa only [sum_singleton] using A.sum_abs_inner_designCol_le_coherenceFunction
      (S := {k}) (mt mem_singleton.mp hjk) ((card_singleton k).trans_le hs)

/-- `μ₁(s) ≤ s μ`: each of the at most `s` terms is at most the coherence. -/
theorem coherenceFunction_le_mul_coherence (A : Matrix m ι ℝ) (s : ℕ) :
    A.coherenceFunction s ≤ s * A.coherence :=
  (A.coherenceFunction_le_iff s (mul_nonneg s.cast_nonneg A.coherence_nonneg)).mpr
    fun i S hi hS ↦ calc
      ∑ j ∈ S, |⟪A.designCol i, A.designCol j⟫| ≤ ∑ _j ∈ S, A.coherence :=
        sum_le_sum fun j hj ↦ A.abs_inner_designCol_le_coherence fun h ↦ hi (h ▸ hj)
      _ = S.card * A.coherence := by rw [sum_const, nsmul_eq_mul]
      _ ≤ s * A.coherence :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) A.coherence_nonneg

omit [DecidableEq ι] in
/-- For unit columns the squared entries of the Gram matrix sum to at most `N (1 + (N - 1) μ²)`,
where `N` is the number of columns: the diagonal entries are `1` and the others are at most `μ`
in absolute value. -/
theorem sum_sum_inner_designCol_sq_le (A : Matrix m ι ℝ) (hcol : ∀ j, ‖A.designCol j‖ = 1) :
    ∑ j, ∑ k, ⟪A.designCol j, A.designCol k⟫ ^ 2 ≤
      Fintype.card ι * (1 + ((Fintype.card ι : ℝ) - 1) * A.coherence ^ 2) := by
  classical
  rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun j _ ↦ ?_
  rw [← add_sum_erase _ _ (mem_univ j), real_inner_self_eq_norm_sq, hcol j]
  refine add_le_add (by norm_num) ?_
  calc ∑ k ∈ univ.erase j, ⟪A.designCol j, A.designCol k⟫ ^ 2
      ≤ ∑ _k ∈ univ.erase j, A.coherence ^ 2 := sum_le_sum fun k hk ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (A.abs_inner_designCol_le_coherence (ne_of_mem_erase hk).symm) 2
    _ = ((Fintype.card ι : ℝ) - 1) * A.coherence ^ 2 := by
        rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ j), card_univ,
          Nat.cast_pred (Fintype.card_pos_iff.mpr ⟨j⟩)]

omit [DecidableEq ι] in
/-- **The Welch bound**, without division: `N ≤ m (1 + (N - 1) μ²)` for `N` unit columns in
`ℝᵐ`. By Cauchy–Schwarz for the trace of `A Aᵀ`, `N² = (tr (A Aᵀ))² ≤ m tr ((A Aᵀ)²)`, and
`tr ((A Aᵀ)²) = tr ((Aᵀ A)²)` is the sum of the squared entries of the Gram matrix. -/
theorem card_le_card_mul_one_add_coherence_sq (A : Matrix m ι ℝ) (hcol : ∀ j, ‖A.designCol j‖ = 1) :
    (Fintype.card ι : ℝ) ≤
      Fintype.card m * (1 + ((Fintype.card ι : ℝ) - 1) * A.coherence ^ 2) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Fintype.card_eq_zero]
    rw [A.coherence_of_subsingleton]
    simp
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hgram (j k : ι) : (Aᵀ * A) j k = ⟪A.designCol j, A.designCol k⟫ := by
    simpa only [designCol_def, Matrix.col, conjTranspose_eq_transpose_of_trivial] using
      (inner_matrix_col_col A A j k).symm
  have htr : (A * Aᵀ).trace = Fintype.card ι := by
    rw [trace_mul_comm, trace]
    simp only [diag_apply, hgram,
      real_inner_self_eq_norm_sq, hcol, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one]
  have hsq : ((A * Aᵀ) * (A * Aᵀ)).trace = ∑ j, ∑ k, ⟪A.designCol j, A.designCol k⟫ ^ 2 := by
    have h : A * Aᵀ * (A * Aᵀ) = A * (Aᵀ * A * Aᵀ) := by simp only [Matrix.mul_assoc]
    rw [h, trace_mul_comm, Matrix.mul_assoc, trace]
    simp only [diag_apply, Matrix.mul_apply (M := Aᵀ * A) (N := Aᵀ * A), hgram]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_comm, sq]
  have hCS := sq_trace_le_card_mul_trace_mul_self (S := A * Aᵀ)
    (by rw [IsSymm, transpose_mul, transpose_transpose])
  rw [htr, hsq] at hCS
  have h := hCS.trans (mul_le_mul_of_nonneg_left (A.sum_sum_inner_designCol_sq_le hcol)
    (Nat.cast_nonneg _))
  rw [sq, mul_left_comm] at h
  exact le_of_mul_le_mul_left h hN

omit [DecidableEq ι] in
/-- **The Welch bound** `μ² ≥ (N - m) / (m (N - 1))` for `N ≥ 1` unit columns in `ℝᵐ`. For
`N = 1` or `m = 0` the left side is the junk value `0` of a division by zero. -/
theorem welch_bound (A : Matrix m ι ℝ) [Nonempty ι] (hcol : ∀ j, ‖A.designCol j‖ = 1) :
    ((Fintype.card ι : ℝ) - Fintype.card m) / (Fintype.card m * ((Fintype.card ι : ℝ) - 1)) ≤
      A.coherence ^ 2 := by
  have h := A.card_le_card_mul_one_add_coherence_sq hcol
  have hN : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
  have hm : (0 : ℝ) ≤ Fintype.card m := Nat.cast_nonneg _
  rcases (mul_nonneg hm (sub_nonneg.mpr hN)).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]
    exact sq_nonneg _
  · rw [div_le_iff₀' h0]
    linarith

end Matrix
