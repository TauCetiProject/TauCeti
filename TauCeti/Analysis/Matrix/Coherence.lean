/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.DesignCol

import TauCeti.LinearAlgebra.Matrix.Trace.Square
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul

/-!
# Coherence of a matrix and the Welch bound

The coherence of a matrix `A : Matrix m ι ℝ` is the largest absolute inner product
`μ = max_{j ≠ k} |⟪a_j, a_k⟫|` of two distinct columns, and its `ℓ¹`-coherence function is
`μ₁(s) = max_i max_{S ∌ i, |S| ≤ s} ∑_{j ∈ S} |⟪a_i, a_j⟫|`. These suprema are taken in
`ℝ≥0`, with value `0` for an empty family, and then coerced to `ℝ`. For unit columns a small
coherence makes every small set of columns nearly orthonormal, which is how coherence enters sparse
recovery; the Welch bound limits how small the coherence of `N` unit vectors in `ℝᵐ` can be.

## Main definitions

* `Matrix.coherence A`: the coherence of the columns of `A`.
* `Matrix.coherenceFunction A s`: the `ℓ¹`-coherence function of the columns of `A`.

## Main results

* `Matrix.abs_inner_designCol_le_coherence`, `Matrix.coherence_le_iff`,
  `Matrix.sum_abs_inner_designCol_le_coherenceFunction`, `Matrix.coherenceFunction_le_iff`: the
  two numbers as least nonnegative upper bounds.
* `Matrix.exists_abs_inner_designCol_eq_coherence`, `Matrix.exists_sum_eq_coherenceFunction`:
  maximizing witnesses for nonempty families.
* `Matrix.coherence_le_coherenceFunction`, `Matrix.coherenceFunction_le_mul_coherence`:
  `μ ≤ μ₁(s)` for `s ≥ 1`, and `μ₁(s) ≤ s μ`.
* `Matrix.coherenceFunction_one`, `Matrix.coherenceFunction_min`: the first value and saturation
  at `N - 1`, where `N` is the number of columns.
* `Matrix.card_le_card_mul_one_add_coherence_sq`: the Welch bound
  `N ≤ m (1 + (N - 1) μ²)` for `N` unit columns in `ℝᵐ`, including zero or one column.
* `Matrix.welch_bound`: `μ² ≥ (N - m) / (m (N - 1))` for `N ≥ 1` unit columns in `ℝᵐ`.
  For `m > 0` and `N > 1` this is a rearrangement of the undivided bound.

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
theorem coherence_nonneg (A : Matrix m ι ℝ) : 0 ≤ A.coherence := by
  rw [coherence_def]
  exact NNReal.coe_nonneg _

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

/-- If there are at least two columns, a distinct pair attains the coherence. -/
theorem exists_abs_inner_designCol_eq_coherence [Nontrivial ι] (A : Matrix m ι ℝ) :
    ∃ j k, j ≠ k ∧ |⟪A.designCol j, A.designCol k⟫| = A.coherence := by
  obtain ⟨j, k, hjk⟩ := exists_pair_ne ι
  obtain ⟨p, hp, heq⟩ := Finset.exists_mem_eq_sup (univ : Finset ι).offDiag
    ⟨(j, k), mem_offDiag.mpr ⟨mem_univ j, mem_univ k, hjk⟩⟩
    (fun p ↦ ‖⟪A.designCol p.1, A.designCol p.2⟫‖₊)
  refine ⟨p.1, p.2, (mem_offDiag.mp hp).2.2, ?_⟩
  rw [coherence_def, heq, coe_nnNorm, Real.norm_eq_abs]

/-- The `ℓ¹`-coherence function `μ₁(s) = max_i max_{S ∌ i, |S| ≤ s} ∑_{j ∈ S} |⟪a_i, a_j⟫|` of the
columns of `A`. The suprema are taken in `ℝ≥0` with value `0` for an empty family. With the
same convention, requiring `|S| = s` gives the same number when `s ≤ card ι - 1`. -/
def coherenceFunction (A : Matrix m ι ℝ) (s : ℕ) : ℝ := by
  classical
  exact (((univ : Finset ι).sup fun i ↦
    (((univ.erase i).powerset.filter fun S ↦ S.card ≤ s).sup fun S ↦
      ∑ j ∈ S, ‖⟪A.designCol i, A.designCol j⟫‖₊) : ℝ≥0) : ℝ)

/-- The `ℓ¹`-coherence function is the supremum over columns `i` and sets `S` of at most `s` other
columns of the sums of the norms of the inner products. -/
theorem coherenceFunction_def [DecidableEq ι] (A : Matrix m ι ℝ) (s : ℕ) : A.coherenceFunction s =
    ((univ : Finset ι).sup fun i ↦
      (((univ.erase i).powerset.filter fun S ↦ S.card ≤ s).sup fun S ↦
        ∑ j ∈ S, ‖⟪A.designCol i, A.designCol j⟫‖₊) : ℝ≥0) := by
  have herase (i : ι) : @Finset.erase ι (Classical.decEq ι) univ i = univ.erase i := by
    ext j
    simp only [mem_erase]
  simp only [coherenceFunction, herase]

/-- The `ℓ¹`-coherence function is nonnegative. -/
theorem coherenceFunction_nonneg (A : Matrix m ι ℝ) (s : ℕ) : 0 ≤ A.coherenceFunction s := by
  classical
  rw [coherenceFunction_def]
  exact NNReal.coe_nonneg _

/-- The absolute inner products of a column with at most `s` other columns sum to at most
`μ₁(s)`. -/
theorem sum_abs_inner_designCol_le_coherenceFunction (A : Matrix m ι ℝ) {s : ℕ} {i : ι}
    {S : Finset ι} (hi : i ∉ S) (hS : S.card ≤ s) :
    ∑ j ∈ S, |⟪A.designCol i, A.designCol j⟫| ≤ A.coherenceFunction s := by
  classical
  have hmem : S ∈ (univ.erase i).powerset.filter fun S ↦ S.card ≤ s :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_erase.mpr ⟨subset_univ S, hi⟩), hS⟩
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
  classical
  refine ⟨fun h i S hi hS ↦ (A.sum_abs_inner_designCol_le_coherenceFunction hi hS).trans h,
    fun h ↦ ?_⟩
  lift c to ℝ≥0 using hc
  rw [coherenceFunction_def, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine fun i _ ↦ Finset.sup_le fun S hS ↦ ?_
  rw [mem_filter, mem_powerset] at hS
  rw [← NNReal.coe_le_coe]
  simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using
    h i S (subset_erase.mp hS.1).2 hS.2

/-- For a nonempty column type, a column and an admissible set attain `μ₁(s)`. -/
theorem exists_sum_eq_coherenceFunction [Nonempty ι] (A : Matrix m ι ℝ) (s : ℕ) :
    ∃ (i : ι) (S : Finset ι), i ∉ S ∧ S.card ≤ s ∧
      ∑ j ∈ S, |⟪A.designCol i, A.designCol j⟫| = A.coherenceFunction s := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (univ : Finset ι) univ_nonempty
    (fun i ↦ ((univ.erase i).powerset.filter fun S ↦ S.card ≤ s).sup fun S ↦
      ∑ j ∈ S, ‖⟪A.designCol i, A.designCol j⟫‖₊)
  have hempty : ∅ ∈ (univ.erase i).powerset.filter fun S ↦ S.card ≤ s := by simp
  obtain ⟨S, hS, heq⟩ := Finset.exists_mem_eq_sup _ ⟨∅, hempty⟩
    (fun S ↦ ∑ j ∈ S, ‖⟪A.designCol i, A.designCol j⟫‖₊)
  rcases mem_filter.mp hS with ⟨hsub, hcard⟩
  refine ⟨i, S, (subset_erase.mp (mem_powerset.mp hsub)).2, hcard, ?_⟩
  rw [coherenceFunction_def, hi, heq]
  simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]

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

/-- `μ ≤ μ₁(s)` for `s ≥ 1`. -/
theorem coherence_le_coherenceFunction (A : Matrix m ι ℝ) {s : ℕ} (hs : 1 ≤ s) :
    A.coherence ≤ A.coherenceFunction s :=
  (A.coherence_le_iff (A.coherenceFunction_nonneg s)).mpr fun j k hjk ↦ by
    simpa only [sum_singleton] using A.sum_abs_inner_designCol_le_coherenceFunction
      (S := {k}) (mt mem_singleton.mp hjk) ((card_singleton k).trans_le hs)

/-- `μ₁(s) ≤ s μ` for every budget `s`. -/
theorem coherenceFunction_le_mul_coherence (A : Matrix m ι ℝ) (s : ℕ) :
    A.coherenceFunction s ≤ s * A.coherence :=
  (A.coherenceFunction_le_iff s (mul_nonneg s.cast_nonneg A.coherence_nonneg)).mpr
    fun i S hi hS ↦ calc
      ∑ j ∈ S, |⟪A.designCol i, A.designCol j⟫| ≤ S.card * A.coherence := by
        simpa only [nsmul_eq_mul] using S.sum_le_card_nsmul
          (fun j ↦ |⟪A.designCol i, A.designCol j⟫|) A.coherence
          (fun j hj ↦ A.abs_inner_designCol_le_coherence fun h : i = j ↦ hi (h ▸ hj))
      _ ≤ s * A.coherence :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) A.coherence_nonneg

/-- The first value of the `ℓ¹`-coherence function is the coherence. -/
@[simp]
theorem coherenceFunction_one (A : Matrix m ι ℝ) : A.coherenceFunction 1 = A.coherence :=
  le_antisymm (by simpa only [Nat.cast_one, one_mul] using A.coherenceFunction_le_mul_coherence 1)
    (A.coherence_le_coherenceFunction le_rfl)

/-- Budgets above the number of other columns do not change the `ℓ¹`-coherence function. -/
theorem coherenceFunction_min (A : Matrix m ι ℝ) (s : ℕ) :
    A.coherenceFunction s = A.coherenceFunction (min s (Fintype.card ι - 1)) := by
  classical
  apply le_antisymm _ (A.coherenceFunction_mono (Nat.min_le_left _ _))
  refine (A.coherenceFunction_le_iff _ (A.coherenceFunction_nonneg _)).mpr fun i S hi hS ↦ ?_
  have hcard : S.card ≤ Fintype.card ι - 1 := by
    calc
      S.card ≤ (univ.erase i).card := card_le_card (subset_erase.mpr ⟨subset_univ S, hi⟩)
      _ = Fintype.card ι - 1 := by rw [card_erase_of_mem (mem_univ i), card_univ]
  exact A.sum_abs_inner_designCol_le_coherenceFunction hi (le_min hS hcard)

/-- A matrix with at most one column has `ℓ¹`-coherence function identically zero. -/
@[simp]
theorem coherenceFunction_of_subsingleton [Subsingleton ι] (A : Matrix m ι ℝ) (s : ℕ) :
    A.coherenceFunction s = 0 :=
  le_antisymm (by simpa only [coherence_of_subsingleton, mul_zero] using
    A.coherenceFunction_le_mul_coherence s) (A.coherenceFunction_nonneg s)

/-- For unit columns the squared entries of the Gram matrix sum to at most `N (1 + (N - 1) μ²)`,
where `N` is the number of columns. -/
theorem sum_sum_inner_designCol_sq_le (A : Matrix m ι ℝ) (hcol : ∀ j, ‖A.designCol j‖ = 1) :
    ∑ j, ∑ k, ⟪A.designCol j, A.designCol k⟫ ^ 2 ≤
      Fintype.card ι * (1 + ((Fintype.card ι : ℝ) - 1) * A.coherence ^ 2) := by
  classical
  rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun j _ ↦ ?_
  rw [← add_sum_erase _ _ (mem_univ j), real_inner_self_eq_norm_sq, hcol j]
  refine add_le_add (by norm_num) ?_
  calc ∑ k ∈ univ.erase j, ⟪A.designCol j, A.designCol k⟫ ^ 2
      ≤ (univ.erase j).card • A.coherence ^ 2 :=
        (univ.erase j).sum_le_card_nsmul _ _ fun k hk ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (A.abs_inner_designCol_le_coherence (ne_of_mem_erase hk).symm) 2
    _ = ((Fintype.card ι : ℝ) - 1) * A.coherence ^ 2 := by
        rw [nsmul_eq_mul, card_erase_of_mem (mem_univ j), card_univ,
          Nat.cast_pred (Fintype.card_pos_iff.mpr ⟨j⟩)]

/-- **The Welch bound**, without division: `N ≤ m (1 + (N - 1) μ²)` for `N` unit columns in
`ℝᵐ`. This form needs no positive denominator and allows zero or one column.
See also `Matrix.sq_trace_le_card_mul_trace_mul_self`, the trace inequality underlying
this bound. -/
theorem card_le_card_mul_one_add_coherence_sq (A : Matrix m ι ℝ) (hcol : ∀ j, ‖A.designCol j‖ = 1) :
    (Fintype.card ι : ℝ) ≤
      Fintype.card m * (1 + ((Fintype.card ι : ℝ) - 1) * A.coherence ^ 2) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Fintype.card_eq_zero]
    rw [A.coherence_of_subsingleton]
    simp
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hgram (j k : ι) : (Aᵀ * A) j k = ⟪A.designCol j, A.designCol k⟫ := by
    simpa only [designCol_def, col_def, conjTranspose_eq_transpose_of_trivial] using
      (inner_matrix_col_col A A j k).symm
  have htr : (A * Aᵀ).trace = Fintype.card ι := by
    rw [trace_mul_comm, trace]
    simp only [diag_apply, hgram,
      real_inner_self_eq_norm_sq, hcol, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one]
  have hsq : ((A * Aᵀ) * (A * Aᵀ)).trace = ∑ j, ∑ k, ⟪A.designCol j, A.designCol k⟫ ^ 2 := by
    rw [← pow_two, trace_mul_pow_comm_of_ne_zero A Aᵀ (by decide : 2 ≠ 0), pow_two,
      ← A.isSymm_transpose_mul_self.eq, trace_transpose_mul_eq_sum]
    simp only [A.isSymm_transpose_mul_self.eq, hgram, pow_two]
  have hCS := sq_trace_le_card_mul_trace_mul_self A.isSymm_mul_transpose_self
  rw [htr, hsq] at hCS
  have h := hCS.trans (mul_le_mul_of_nonneg_left (A.sum_sum_inner_designCol_sq_le hcol)
    (Nat.cast_nonneg _))
  rw [sq, mul_left_comm] at h
  exact le_of_mul_le_mul_left h hN

/-- **The Welch bound** `μ² ≥ (N - m) / (m (N - 1))` for `N ≥ 1` unit columns in `ℝᵐ`. For
`N = 1` the quotient is `0` by Lean’s division-by-zero convention. Nonempty unit columns
exclude `m = 0`. -/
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
