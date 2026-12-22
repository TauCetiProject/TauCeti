/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.BigOperators.Sum.MaxSubsetSum
public import TauCeti.Analysis.Matrix.DesignCol

import Mathlib.Data.Finset.CastCard
import TauCeti.Analysis.InnerProductSpace.Gram.RowSum
import TauCeti.Analysis.InnerProductSpace.Gram.SumNormInnerSq

/-!
# Coherence of a matrix and the Welch bound

The coherence of a matrix `A : Matrix m ι 𝕜` over `𝕜 = ℝ` or `ℂ` is the largest norm
`μ = max_{j ≠ k} |⟪a_j, a_k⟫|` of the inner product of two distinct columns, and its
`ℓ¹`-coherence function is `μ₁(s) = max_i max_{S ∌ i, |S| ≤ s} ∑_{j ∈ S} |⟪a_i, a_j⟫|`. These
suprema are taken in `ℝ≥0`, with value `0` for an empty family, and then coerced to `ℝ`. For unit
columns a small coherence makes every small set of columns nearly orthonormal, which is how
coherence enters sparse recovery; the Welch bound limits how small the coherence of `N` unit
vectors in `𝕜ᵐ` can be.

## Main definitions

* `Matrix.coherence A`: the coherence of the columns of `A`.
* `Matrix.coherenceFunction A s`: the `ℓ¹`-coherence function of the columns of `A`.

## Main results

* `Matrix.norm_inner_designCol_le_coherence`, `Matrix.coherence_le_iff`,
  `Matrix.sum_norm_inner_designCol_le_coherenceFunction`, `Matrix.coherenceFunction_le_iff`: the
  two numbers as least nonnegative upper bounds; `Matrix.coherenceFunction_le_iff_card_eq`: the
  same for sets of exactly `s` other columns when `s ≤ N - 1`, where `N` is the number of columns.
* `Matrix.coherenceFunction_eq_sup'_maxSubsetSum`: each row maximum in `μ₁(s)` is the largest sum
  `TauCeti.maxSubsetSum` of `min s (N - 1)` entries of the absolute Gram row with zero diagonal.
* `Matrix.exists_norm_inner_designCol_eq_coherence`, `Matrix.exists_sum_eq_coherenceFunction`:
  maximizing witnesses for nonempty families.
* `Matrix.coherence_eq_zero_iff`, `Matrix.coherenceFunction_eq_zero_iff`: both numbers vanish
  exactly for pairwise orthogonal columns (and `μ₁(0) = 0`).
* `Matrix.coherence_le_coherenceFunction`, `Matrix.coherenceFunction_le_mul_coherence`:
  `μ ≤ μ₁(s)` for `s ≥ 1`, and `μ₁(s) ≤ s μ`.
* `Matrix.coherenceFunction_one`, `Matrix.coherenceFunction_min`: `μ₁(1) = μ`, and saturation
  at `N - 1`.
* `Matrix.card_le_card_mul_one_add_coherence_sq`: the Welch bound
  `N ≤ m (1 + (N - 1) μ²)` for `N` unit columns in `𝕜ᵐ`, including zero or one column.
* `Matrix.welch_bound`: `μ² ≥ (N - m) / (m (N - 1))` for `N ≥ 1` unit columns in `𝕜ᵐ`.
  For `m > 0` and `N > 1` this is a rearrangement of the undivided bound.
* `Matrix.welch_bound_eq_iff`: for `N ≥ 2` unit columns, equality holds in the Welch bound exactly
  when the columns form an equiangular tight frame: `|⟪a_j, a_k⟫| = μ` for `j ≠ k` and
  `A Aᴴ = (N / m) I`.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Applied and
  Numerical Harmonic Analysis, Birkhäuser, 2013, Definitions 5.1 and 5.2, p. 111, (5.2), p. 112,
  and Definition 5.6 and Theorem 5.7, p. 114.
* L. R. Welch, *Lower bounds on the maximum cross correlation of signals*, IEEE Transactions on
  Information Theory 20 (1974), 397–399.
-/

public section

noncomputable section

open Finset TauCeti
open scoped InnerProductSpace Matrix NNReal

namespace Matrix

variable {𝕜 m ι : Type*} [RCLike 𝕜] [Fintype m] [Fintype ι]

/-- The coherence `μ = max_{j ≠ k} |⟪a_j, a_k⟫|` of the columns of `A`; `0` when there are fewer
than two columns. The columns are not required to be normalized. -/
def coherence (A : Matrix m ι 𝕜) : ℝ :=
  ((univ : Finset ι).offDiag.sup fun p ↦ ‖⟪A.designCol p.1, A.designCol p.2⟫_𝕜‖₊ : ℝ≥0)

/-- The coherence is the supremum over the off-diagonal pairs of the norms of the inner products
of the columns. -/
theorem coherence_def (A : Matrix m ι 𝕜) : A.coherence =
    ((univ : Finset ι).offDiag.sup fun p ↦ ‖⟪A.designCol p.1, A.designCol p.2⟫_𝕜‖₊ : ℝ≥0) :=
  (rfl)

/-- The coherence is nonnegative. -/
theorem coherence_nonneg (A : Matrix m ι 𝕜) : 0 ≤ A.coherence := by
  rw [coherence_def]
  exact NNReal.coe_nonneg _

/-- The inner product of two distinct columns is at most the coherence in norm. -/
theorem norm_inner_designCol_le_coherence (A : Matrix m ι 𝕜) {j k : ι} (hjk : j ≠ k) :
    ‖⟪A.designCol j, A.designCol k⟫_𝕜‖ ≤ A.coherence := by
  have h := Finset.le_sup (b := (j, k))
    (f := fun p : ι × ι ↦ ‖⟪A.designCol p.1, A.designCol p.2⟫_𝕜‖₊)
    (mem_offDiag.mpr ⟨mem_univ j, mem_univ k, hjk⟩)
  rw [coherence_def]
  simpa only [coe_nnNorm] using NNReal.coe_le_coe.mpr h

/-- The coherence is at most `c ≥ 0` exactly when the inner products of distinct columns are at
most `c` in norm. -/
theorem coherence_le_iff (A : Matrix m ι 𝕜) {c : ℝ} (hc : 0 ≤ c) :
    A.coherence ≤ c ↔ ∀ j k, j ≠ k → ‖⟪A.designCol j, A.designCol k⟫_𝕜‖ ≤ c := by
  refine ⟨fun h j k hjk ↦ (A.norm_inner_designCol_le_coherence hjk).trans h, fun h ↦ ?_⟩
  lift c to ℝ≥0 using hc
  rw [coherence_def, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro p hp
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact h p.1 p.2 (mem_offDiag.mp hp).2.2

/-- The coherence vanishes exactly when the columns are pairwise orthogonal. -/
theorem coherence_eq_zero_iff (A : Matrix m ι 𝕜) :
    A.coherence = 0 ↔ ∀ j k, j ≠ k → ⟪A.designCol j, A.designCol k⟫_𝕜 = 0 := by
  refine ⟨fun h j k hjk ↦ norm_le_zero_iff.mp (h ▸ A.norm_inner_designCol_le_coherence hjk),
    fun h ↦ le_antisymm ((A.coherence_le_iff le_rfl).mpr fun j k hjk ↦ ?_) A.coherence_nonneg⟩
  rw [h j k hjk, norm_zero]

/-- A matrix with at most one column has coherence `0`. -/
@[simp]
theorem coherence_of_subsingleton [Subsingleton ι] (A : Matrix m ι 𝕜) : A.coherence = 0 :=
  A.coherence_eq_zero_iff.mpr fun j k hjk ↦ absurd (Subsingleton.elim j k) hjk

/-- If there are at least two columns, a distinct pair attains the coherence. -/
theorem exists_norm_inner_designCol_eq_coherence [Nontrivial ι] (A : Matrix m ι 𝕜) :
    ∃ j k, j ≠ k ∧ ‖⟪A.designCol j, A.designCol k⟫_𝕜‖ = A.coherence := by
  obtain ⟨j, k, hjk⟩ := exists_pair_ne ι
  obtain ⟨p, hp, heq⟩ := Finset.exists_mem_eq_sup (univ : Finset ι).offDiag
    ⟨(j, k), mem_offDiag.mpr ⟨mem_univ j, mem_univ k, hjk⟩⟩
    (fun p ↦ ‖⟪A.designCol p.1, A.designCol p.2⟫_𝕜‖₊)
  refine ⟨p.1, p.2, (mem_offDiag.mp hp).2.2, ?_⟩
  rw [coherence_def, heq, coe_nnNorm]

/-- The `ℓ¹`-coherence function `μ₁(s) = max_i max_{S ∌ i, |S| ≤ s} ∑_{j ∈ S} |⟪a_i, a_j⟫|` of the
columns of `A`. The suprema are taken in `ℝ≥0` with value `0` for an empty family. With the
same convention, requiring `|S| = s` gives the same number when `s ≤ card ι - 1`
(`Matrix.coherenceFunction_le_iff_card_eq`). -/
def coherenceFunction (A : Matrix m ι 𝕜) (s : ℕ) : ℝ := by
  classical
  exact (((univ : Finset ι).sup fun i ↦
    (((univ.erase i).powerset.filter fun S ↦ S.card ≤ s).sup fun S ↦
      ∑ j ∈ S, ‖⟪A.designCol i, A.designCol j⟫_𝕜‖₊) : ℝ≥0) : ℝ)

/-- The `ℓ¹`-coherence function is the supremum over columns `i` and sets `S` of at most `s` other
columns of the sums of the norms of the inner products. -/
theorem coherenceFunction_def [DecidableEq ι] (A : Matrix m ι 𝕜) (s : ℕ) :
    A.coherenceFunction s =
      ((univ : Finset ι).sup fun i ↦
        (((univ.erase i).powerset.filter fun S ↦ S.card ≤ s).sup fun S ↦
          ∑ j ∈ S, ‖⟪A.designCol i, A.designCol j⟫_𝕜‖₊) : ℝ≥0) := by
  have herase (i : ι) : @Finset.erase ι (Classical.decEq ι) univ i = univ.erase i := by
    ext j
    simp only [mem_erase]
  simp only [coherenceFunction, herase]

/-- The `ℓ¹`-coherence function is nonnegative. -/
theorem coherenceFunction_nonneg (A : Matrix m ι 𝕜) (s : ℕ) : 0 ≤ A.coherenceFunction s := by
  classical
  rw [coherenceFunction_def]
  exact NNReal.coe_nonneg _

/-- The norms of the inner products of a column with at most `s` other columns sum to at most
`μ₁(s)`. -/
theorem sum_norm_inner_designCol_le_coherenceFunction (A : Matrix m ι 𝕜) {s : ℕ} {i : ι}
    {S : Finset ι} (hi : i ∉ S) (hS : S.card ≤ s) :
    ∑ j ∈ S, ‖⟪A.designCol i, A.designCol j⟫_𝕜‖ ≤ A.coherenceFunction s := by
  classical
  have hmem : S ∈ (univ.erase i).powerset.filter fun S ↦ S.card ≤ s :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_erase.mpr ⟨subset_univ S, hi⟩), hS⟩
  have h1 := Finset.le_sup (f := fun S ↦ ∑ j ∈ S, ‖⟪A.designCol i, A.designCol j⟫_𝕜‖₊) hmem
  have h2 := Finset.le_sup (f := fun i ↦
    ((univ.erase i).powerset.filter fun S ↦ S.card ≤ s).sup fun S ↦
      ∑ j ∈ S, ‖⟪A.designCol i, A.designCol j⟫_𝕜‖₊) (mem_univ i)
  have h := NNReal.coe_le_coe.mpr (h1.trans h2)
  rw [coherenceFunction_def]
  simpa only [NNReal.coe_sum, coe_nnNorm] using h

/-- `μ₁(s) ≤ c` for `c ≥ 0` exactly when the norms of the inner products of every column with
every set of at most `s` other columns sum to at most `c`. -/
theorem coherenceFunction_le_iff (A : Matrix m ι 𝕜) (s : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    A.coherenceFunction s ≤ c ↔ ∀ (i : ι) (S : Finset ι), i ∉ S → S.card ≤ s →
      ∑ j ∈ S, ‖⟪A.designCol i, A.designCol j⟫_𝕜‖ ≤ c := by
  classical
  refine ⟨fun h i S hi hS ↦ (A.sum_norm_inner_designCol_le_coherenceFunction hi hS).trans h,
    fun h ↦ ?_⟩
  lift c to ℝ≥0 using hc
  rw [coherenceFunction_def, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine fun i _ ↦ Finset.sup_le fun S hS ↦ ?_
  rw [mem_filter, mem_powerset] at hS
  rw [← NNReal.coe_le_coe]
  simpa only [NNReal.coe_sum, coe_nnNorm] using h i S (subset_erase.mp hS.1).2 hS.2

/-- For `s ≤ card ι - 1`, `μ₁(s) ≤ c` for `c ≥ 0` exactly when the norms of the inner products of
every column with every set of exactly `s` other columns sum to at most `c`. -/
theorem coherenceFunction_le_iff_card_eq (A : Matrix m ι 𝕜) {s : ℕ}
    (hs : s ≤ Fintype.card ι - 1) {c : ℝ} (hc : 0 ≤ c) :
    A.coherenceFunction s ≤ c ↔ ∀ (i : ι) (S : Finset ι), i ∉ S → S.card = s →
      ∑ j ∈ S, ‖⟪A.designCol i, A.designCol j⟫_𝕜‖ ≤ c := by
  classical
  rw [A.coherenceFunction_le_iff s hc]
  refine ⟨fun h i S hi hS ↦ h i S hi hS.le, fun h i S hi hS ↦ ?_⟩
  obtain ⟨T, hST, hT, hTs⟩ := exists_subsuperset_card_eq
    (subset_erase.mpr ⟨subset_univ S, hi⟩) hS
    (by rwa [card_erase_of_mem (mem_univ i), card_univ])
  exact (sum_le_sum_of_subset_of_nonneg hST fun _ _ _ ↦ norm_nonneg _).trans
    (h i T (subset_erase.mp hT).2 hTs)

/-- For a nonempty column type, a column and an admissible set attain `μ₁(s)`. -/
theorem exists_sum_eq_coherenceFunction [Nonempty ι] (A : Matrix m ι 𝕜) (s : ℕ) :
    ∃ (i : ι) (S : Finset ι), i ∉ S ∧ S.card ≤ s ∧
      ∑ j ∈ S, ‖⟪A.designCol i, A.designCol j⟫_𝕜‖ = A.coherenceFunction s := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (univ : Finset ι) univ_nonempty
    (fun i ↦ ((univ.erase i).powerset.filter fun S ↦ S.card ≤ s).sup fun S ↦
      ∑ j ∈ S, ‖⟪A.designCol i, A.designCol j⟫_𝕜‖₊)
  have hempty : ∅ ∈ (univ.erase i).powerset.filter fun S ↦ S.card ≤ s := by simp
  obtain ⟨S, hS, heq⟩ := Finset.exists_mem_eq_sup _ ⟨∅, hempty⟩
    (fun S ↦ ∑ j ∈ S, ‖⟪A.designCol i, A.designCol j⟫_𝕜‖₊)
  rcases mem_filter.mp hS with ⟨hsub, hcard⟩
  refine ⟨i, S, (subset_erase.mp (mem_powerset.mp hsub)).2, hcard, ?_⟩
  rw [coherenceFunction_def, hi, heq]
  simp only [NNReal.coe_sum, coe_nnNorm]

/-- The `ℓ¹`-coherence function is monotone in `s`. -/
theorem coherenceFunction_mono (A : Matrix m ι 𝕜) {s t : ℕ} (h : s ≤ t) :
    A.coherenceFunction s ≤ A.coherenceFunction t :=
  (A.coherenceFunction_le_iff s (A.coherenceFunction_nonneg t)).mpr fun _ _ hi hS ↦
    A.sum_norm_inner_designCol_le_coherenceFunction hi (hS.trans h)

/-- `μ₁(0) = 0`. -/
@[simp]
theorem coherenceFunction_zero (A : Matrix m ι 𝕜) : A.coherenceFunction 0 = 0 :=
  le_antisymm ((A.coherenceFunction_le_iff 0 le_rfl).mpr fun i S _ hS ↦ by
    rw [card_eq_zero.mp (Nat.le_zero.mp hS), sum_empty]) (A.coherenceFunction_nonneg 0)

/-- `μ ≤ μ₁(s)` for `s ≥ 1`. -/
theorem coherence_le_coherenceFunction (A : Matrix m ι 𝕜) {s : ℕ} (hs : 1 ≤ s) :
    A.coherence ≤ A.coherenceFunction s :=
  (A.coherence_le_iff (A.coherenceFunction_nonneg s)).mpr fun j k hjk ↦ by
    simpa only [sum_singleton] using A.sum_norm_inner_designCol_le_coherenceFunction
      (S := {k}) (mt mem_singleton.mp hjk) ((card_singleton k).trans_le hs)

/-- `μ₁(s) ≤ s μ` for every budget `s`. -/
theorem coherenceFunction_le_mul_coherence (A : Matrix m ι 𝕜) (s : ℕ) :
    A.coherenceFunction s ≤ s * A.coherence :=
  (A.coherenceFunction_le_iff s (mul_nonneg s.cast_nonneg A.coherence_nonneg)).mpr
    fun i S hi hS ↦ calc
      ∑ j ∈ S, ‖⟪A.designCol i, A.designCol j⟫_𝕜‖ ≤ S.card * A.coherence := by
        simpa only [nsmul_eq_mul] using S.sum_le_card_nsmul
          (fun j ↦ ‖⟪A.designCol i, A.designCol j⟫_𝕜‖) A.coherence
          (fun j hj ↦ A.norm_inner_designCol_le_coherence fun h : i = j ↦ hi (h ▸ hj))
      _ ≤ s * A.coherence :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) A.coherence_nonneg

/-- `μ₁(s) = 0` exactly when `s = 0` or the columns are pairwise orthogonal (coherence `0`). -/
theorem coherenceFunction_eq_zero_iff (A : Matrix m ι 𝕜) (s : ℕ) :
    A.coherenceFunction s = 0 ↔ s = 0 ∨ A.coherence = 0 := by
  refine ⟨fun h ↦ or_iff_not_imp_left.mpr fun hs ↦ le_antisymm
    (h ▸ A.coherence_le_coherenceFunction (Nat.one_le_iff_ne_zero.mpr hs)) A.coherence_nonneg, ?_⟩
  rintro (rfl | h)
  · exact A.coherenceFunction_zero
  · exact le_antisymm (by simpa only [h, mul_zero] using A.coherenceFunction_le_mul_coherence s)
      (A.coherenceFunction_nonneg s)

/-- `μ₁(1) = μ`: at budget `1` the `ℓ¹`-coherence function is the coherence. -/
@[simp]
theorem coherenceFunction_one (A : Matrix m ι 𝕜) : A.coherenceFunction 1 = A.coherence :=
  le_antisymm (by simpa only [Nat.cast_one, one_mul] using A.coherenceFunction_le_mul_coherence 1)
    (A.coherence_le_coherenceFunction le_rfl)

/-- Budgets above the number of other columns do not change the `ℓ¹`-coherence function. -/
theorem coherenceFunction_min (A : Matrix m ι 𝕜) (s : ℕ) :
    A.coherenceFunction s = A.coherenceFunction (min s (Fintype.card ι - 1)) := by
  classical
  apply le_antisymm _ (A.coherenceFunction_mono (Nat.min_le_left _ _))
  refine (A.coherenceFunction_le_iff _ (A.coherenceFunction_nonneg _)).mpr fun i S hi hS ↦ ?_
  have hcard : S.card ≤ Fintype.card ι - 1 := by
    calc
      S.card ≤ (univ.erase i).card := card_le_card (subset_erase.mpr ⟨subset_univ S, hi⟩)
      _ = Fintype.card ι - 1 := by rw [card_erase_of_mem (mem_univ i), card_univ]
  exact A.sum_norm_inner_designCol_le_coherenceFunction hi (le_min hS hcard)

/-- For a nonempty column type, `μ₁(s)` is the largest over the columns `i` of the largest sum
`TauCeti.maxSubsetSum` of `min s (card ι - 1)` entries of the row
`j ↦ |⟪a_i, a_j⟫|` with its diagonal entry replaced by `0`. -/
theorem coherenceFunction_eq_sup'_maxSubsetSum [Nonempty ι] [DecidableEq ι]
    (A : Matrix m ι 𝕜) (s : ℕ) :
    A.coherenceFunction s = univ.sup' univ_nonempty fun i ↦
      maxSubsetSum ⟨min s (Fintype.card ι - 1),
        (min_le_right _ _).trans_lt (Nat.sub_lt Fintype.card_pos one_pos)⟩
        fun j ↦ if j = i then 0 else ‖⟪A.designCol i, A.designCol j⟫_𝕜‖ := by
  set t : Fin (Fintype.card ι) := ⟨min s (Fintype.card ι - 1),
    (min_le_right _ _).trans_lt (Nat.sub_lt Fintype.card_pos one_pos)⟩
  set f : ι → ι → ℝ := fun i j ↦ if j = i then 0 else ‖⟪A.designCol i, A.designCol j⟫_𝕜‖
  have hf (i : ι) {S : Finset ι} (hS : i ∉ S) :
      ∑ j ∈ S, f i j = ∑ j ∈ S, ‖⟪A.designCol i, A.designCol j⟫_𝕜‖ :=
    sum_congr rfl fun j hj ↦ ite_eq_right fun h : j = i ↦ hS (h ▸ hj)
  have hc : 0 ≤ univ.sup' univ_nonempty fun i ↦ maxSubsetSum t (f i) := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨T, -, hT⟩ := exists_sum_eq_maxSubsetSum t (f i)
    refine le_trans ?_ (le_sup' (fun i ↦ maxSubsetSum t (f i)) (mem_univ i))
    exact hT ▸ sum_nonneg fun j _ ↦ by dsimp only [f]; split_ifs <;> positivity
  refine le_antisymm ?_
    (sup'_le _ _ fun i _ ↦ maxSubsetSum_le_iff.mpr fun T hT ↦ ?_)
  · rw [A.coherenceFunction_min s]
    refine (A.coherenceFunction_le_iff_card_eq (min_le_right _ _) hc).mpr fun i S hi hS ↦ ?_
    rw [← hf i hi]
    exact (sum_le_maxSubsetSum hS).trans
      (le_sup' (fun i ↦ maxSubsetSum t (f i)) (mem_univ i))
  · -- Dropping the zero diagonal entry leaves at most `s` other columns.
    rw [← sum_erase T (ite_eq_left rfl : f i i = 0), hf i (notMem_erase i T)]
    exact A.sum_norm_inner_designCol_le_coherenceFunction (notMem_erase i T)
      (card_erase_le.trans (hT.trans_le (min_le_left _ _)))

/-- A matrix with at most one column has `ℓ¹`-coherence function identically zero. -/
@[simp]
theorem coherenceFunction_of_subsingleton [Subsingleton ι] (A : Matrix m ι 𝕜) (s : ℕ) :
    A.coherenceFunction s = 0 :=
  (A.coherenceFunction_eq_zero_iff s).mpr (Or.inr A.coherence_of_subsingleton)

/-- **The Welch bound**, without division: `N ≤ m (1 + (N - 1) μ²)` for `N` unit columns in
`𝕜ᵐ`. This form needs no positive denominator and allows zero or one column. -/
theorem card_le_card_mul_one_add_coherence_sq (A : Matrix m ι 𝕜)
    (hcol : ∀ j, ‖A.designCol j‖ = 1) :
    (Fintype.card ι : ℝ) ≤
      Fintype.card m * (1 + ((Fintype.card ι : ℝ) - 1) * A.coherence ^ 2) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Fintype.card_eq_zero, A.coherence_of_subsingleton]
    simp
  simpa only [finrank_euclideanSpace] using card_le_finrank_mul_one_add_mul_sq hcol
    fun _ _ ↦ A.norm_inner_designCol_le_coherence

/-- **The Welch bound** `μ² ≥ (N - m) / (m (N - 1))` for `N ≥ 1` unit columns in `𝕜ᵐ`. For
`N = 1` the quotient is `0` by Lean’s division-by-zero convention. Nonempty unit columns
exclude `m = 0`. -/
theorem welch_bound (A : Matrix m ι 𝕜) [Nonempty ι] (hcol : ∀ j, ‖A.designCol j‖ = 1) :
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

/-- For unit columns, the squared Frobenius distance from `A Aᴴ` to `(N / m) I` plus the
off-diagonal deficits `μ² - |⟪a_j, a_k⟫|²` is `N + N (N - 1) μ² - N² / m`. -/
private theorem welch_defect_identity [DecidableEq m] [DecidableEq ι] (A : Matrix m ι 𝕜)
    (hcol : ∀ j, ‖A.designCol j‖ = 1) :
    ∑ p, ∑ q, ‖(A * Aᴴ - ((Fintype.card ι : ℝ) / Fintype.card m) •
        (1 : Matrix m m 𝕜)) p q‖ ^ 2 +
      ∑ j, ∑ k ∈ univ.erase j, (A.coherence ^ 2 - ‖⟪A.designCol j, A.designCol k⟫_𝕜‖ ^ 2) =
      Fintype.card ι + Fintype.card ι * ((Fintype.card ι : ℝ) - 1) * A.coherence ^ 2 -
        (Fintype.card ι : ℝ) ^ 2 / Fintype.card m := by
  have hS : ∑ j, ∑ k, ‖⟪A.designCol j, A.designCol k⟫_𝕜‖ ^ 2 =
      Fintype.card ι + ∑ j, ∑ k ∈ univ.erase j, ‖⟪A.designCol j, A.designCol k⟫_𝕜‖ ^ 2 := by
    simp only [← fun j ↦ add_sum_erase univ (fun k ↦ ‖⟪A.designCol j, A.designCol k⟫_𝕜‖ ^ 2)
      (mem_univ j), sum_add_distrib, TauCeti.norm_inner_self_eq_norm_sq, hcol, one_pow, sum_const,
      card_univ, nsmul_eq_mul, mul_one]
  rw [sum_sum_norm_mul_conjTranspose_sub_smul_one_sq, hS]
  simp only [hcol, sum_sub_distrib, sum_const, nsmul_eq_mul, cast_card_erase_of_mem (mem_univ _),
    card_univ]
  -- Both sides of `(N / m) ^ 2 * m = N ^ 2 / m` vanish when `m = 0`.
  have hc : ((Fintype.card ι : ℝ) / Fintype.card m) ^ 2 * Fintype.card m =
      (Fintype.card ι : ℝ) ^ 2 / Fintype.card m := by
    rcases eq_or_ne (Fintype.card m : ℝ) 0 with hm | hm
    · simp only [hm, div_zero, mul_zero]
    · field_simp
  rw [hc]
  ring

/-- **Equality in the Welch bound.** For at least two unit columns in `𝕜ᵐ`, the coherence
attains the Welch bound, `μ² = (N - m) / (m (N - 1))`, exactly when the columns form an
equiangular tight frame: `|⟪a_j, a_k⟫| = μ` for all `j ≠ k`, and `A Aᴴ = (N / m) I`. -/
theorem welch_bound_eq_iff [DecidableEq m] [Nontrivial ι] (A : Matrix m ι 𝕜)
    (hcol : ∀ j, ‖A.designCol j‖ = 1) :
    A.coherence ^ 2 =
        ((Fintype.card ι : ℝ) - Fintype.card m) / (Fintype.card m * ((Fintype.card ι : ℝ) - 1)) ↔
      (∀ j k, j ≠ k → ‖⟪A.designCol j, A.designCol k⟫_𝕜‖ = A.coherence) ∧
        A * Aᴴ = ((Fintype.card ι : ℝ) / Fintype.card m) • (1 : Matrix m m 𝕜) := by
  classical
  -- A unit column has at least one entry.
  have hm : (0 : ℝ) < Fintype.card m := by
    obtain ⟨j⟩ := (inferInstance : Nonempty ι)
    rcases isEmpty_or_nonempty m with hm | hm
    · simpa only [Subsingleton.elim (A.designCol j) 0, norm_zero, zero_ne_one] using hcol j
    · exact Nat.cast_pos.mpr Fintype.card_pos
  have hN : (1 : ℝ) < Fintype.card ι := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hc : (0 : ℝ) < Fintype.card ι / Fintype.card m := div_pos (by linarith) hm
  have key : (Fintype.card ι : ℝ) / Fintype.card m * (A.coherence ^ 2 * (Fintype.card m *
      ((Fintype.card ι : ℝ) - 1)) - (Fintype.card ι - Fintype.card m)) =
      ∑ p, ∑ q, ‖(A * Aᴴ - ((Fintype.card ι : ℝ) / Fintype.card m) •
        (1 : Matrix m m 𝕜)) p q‖ ^ 2 +
      ∑ j, ∑ k ∈ univ.erase j, (A.coherence ^ 2 - ‖⟪A.designCol j, A.designCol k⟫_𝕜‖ ^ 2) := by
    rw [welch_defect_identity A hcol]
    field_simp
    ring
  have hF : ∀ p, 0 ≤ ∑ q, ‖(A * Aᴴ - ((Fintype.card ι : ℝ) / Fintype.card m) •
      (1 : Matrix m m 𝕜)) p q‖ ^ 2 := fun _ ↦ sum_nonneg fun _ _ ↦ by positivity
  have hD : ∀ j, ∀ k ∈ univ.erase j,
      0 ≤ A.coherence ^ 2 - ‖⟪A.designCol j, A.designCol k⟫_𝕜‖ ^ 2 := fun j k hk ↦
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _)
      (A.norm_inner_designCol_le_coherence (ne_of_mem_erase hk).symm) 2)
  rw [eq_div_iff (mul_pos hm (sub_pos.mpr hN)).ne', ← sub_eq_zero, ← mul_right_inj' hc.ne',
    mul_zero, key, add_eq_zero_iff_of_nonneg_left (sum_nonneg fun p _ ↦ hF p)
      (sum_nonneg fun j _ ↦ sum_nonneg (hD j)), and_comm, ← sub_eq_zero (a := A * Aᴴ),
    ← Matrix.ext_iff]
  refine and_congr ⟨fun h0 j k hjk ↦ ?_, fun h0 ↦ sum_eq_zero fun j _ ↦ sum_eq_zero fun k hk ↦ ?_⟩
    ⟨fun h0 p q ↦ ?_, fun h0 ↦ sum_eq_zero fun p _ ↦ sum_eq_zero fun q _ ↦ ?_⟩
  · have h1 := (sum_eq_zero_iff_of_nonneg (hD j)).mp
      ((sum_eq_zero_iff_of_nonneg fun j _ ↦ sum_nonneg (hD j)).mp h0 j (mem_univ j)) k
      (mem_erase.mpr ⟨hjk.symm, mem_univ k⟩)
    exact (pow_left_inj₀ (norm_nonneg _) A.coherence_nonneg two_ne_zero).mp (sub_eq_zero.mp h1).symm
  · rw [h0 j k (ne_of_mem_erase hk).symm, sub_self]
  · have h1 := (sum_eq_zero_iff_of_nonneg fun q _ ↦ by positivity).mp
      ((sum_eq_zero_iff_of_nonneg fun p _ ↦ hF p).mp h0 p (mem_univ p)) q (mem_univ q)
    rw [Matrix.zero_apply]
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)
  · rw [h0 p q, Matrix.zero_apply, norm_zero, zero_pow two_ne_zero]

end Matrix
