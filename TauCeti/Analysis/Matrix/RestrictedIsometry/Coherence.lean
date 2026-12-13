/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Coherence
public import TauCeti.Analysis.Matrix.RestrictedIsometry
import TauCeti.Analysis.Matrix.EntrywiseOpNorm

/-!
# Restricted isometry constants from coherence

For a real matrix `A` with columns `a_j`, the restricted isometry constant `δₛ` is the largest
deviation `‖A_Sᵀ A_S - 1‖` of the Gram matrix of at most `s` columns from the identity, the
coherence is `μ = max_{j ≠ k} |⟪a_j, a_k⟫|`, and `μ₁` is the `ℓ¹`-coherence function. For unit
columns the Gram matrix `A_Sᵀ A_S` has diagonal `1` and off-diagonal entries `⟪a_j, a_k⟫`, so
`A_Sᵀ A_S - 1` is a symmetric matrix with zero diagonal whose absolute row sums are at most
`μ₁(|S| - 1)`; by the Schur test its operator norm is at most `μ₁(|S| - 1)`, which gives
`δₛ ≤ μ₁(s - 1)`, `δ₁ = 0` and `δ₂ ≤ μ`. Conversely every off-diagonal entry of the Gram matrix of
two columns is bounded by its operator norm, so `μ ≤ δ₂` for every matrix.

## Main results

* `Matrix.norm_inner_designCol_le_restrictedGramDeviation`: `|⟪a_j, a_k⟫|` is at most the Gram
  deviation of any set containing the distinct columns `j` and `k`.
* `Matrix.coherence_le_restrictedIsometryConstant_two`: `μ ≤ δ₂`, for every matrix.
* `Matrix.restrictedGramDeviation_le_coherenceFunction`: for unit columns, the Gram deviation of
  `S` is at most `μ₁(|S| - 1)`.
* `Matrix.restrictedIsometryConstant_le_coherenceFunction_sub_one`: for unit columns,
  `δₛ ≤ μ₁(s - 1)`.
* `Matrix.restrictedIsometryConstant_one`, `Matrix.restrictedIsometryConstant_two`: for unit
  columns, `δ₁ = 0` and `δ₂ = μ`.
* `Matrix.restrictedIsometryConstant_le_coherenceFunction`: the three statements together
  (Foucart–Rauhut, Theorem 5.3 and Proposition 6.2).

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Theorem 5.3, p. 112, and Proposition 6.2, p. 134.
-/

public section

open Finset
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

namespace Matrix

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The `(j, k)` entry of the Gram matrix `A_Sᵀ A_S - 1` of the columns in `S`: the inner product
`⟪a_j, a_k⟫` of the columns, minus `1` on the diagonal. -/
theorem transpose_submatrix_mul_submatrix_sub_one_apply (A : Matrix m ι ℝ) (S : Finset ι)
    (j k : S) :
    ((A.submatrix id (Subtype.val : S → ι))ᵀ * A.submatrix id (Subtype.val : S → ι) -
      1 : Matrix S S ℝ) j k =
      ⟪A.designCol j, A.designCol k⟫ - (1 : Matrix S S ℝ) j k := by
  rw [Matrix.sub_apply, inner_designCol_designCol]
  rfl

omit [Fintype ι] in
/-- The inner product of two distinct columns in `S` is at most the Gram deviation of `S` in
absolute value: it is an entry of `A_Sᵀ A_S - 1`. -/
theorem norm_inner_designCol_le_restrictedGramDeviation (A : Matrix m ι ℝ) {S : Finset ι}
    {j k : ι} (hj : j ∈ S) (hk : k ∈ S) (hjk : j ≠ k) :
    ‖⟪A.designCol j, A.designCol k⟫‖ ≤ A.restrictedGramDeviation S := by
  have h := norm_apply_le_l2_opNorm
    ((A.submatrix id (Subtype.val : S → ι))ᵀ * A.submatrix id (Subtype.val : S → ι) -
      1 : Matrix S S ℝ) ⟨j, hj⟩ ⟨k, hk⟩
  rwa [transpose_submatrix_mul_submatrix_sub_one_apply,
    one_apply_ne fun h ↦ hjk (congrArg Subtype.val h), sub_zero,
    ← coe_restrictedGramDeviation] at h

/-- **The coherence is at most `δ₂`**: the inner product of two distinct columns is an entry of
the Gram deviation of the two columns. No normalization of the columns is needed. -/
theorem coherence_le_restrictedIsometryConstant_two (A : Matrix m ι ℝ) :
    A.coherence ≤ A.restrictedIsometryConstant 2 := by
  refine (A.coherence_le_iff (A.restrictedIsometryConstant_nonneg 2)).2 fun j k hjk ↦ ?_
  refine (A.norm_inner_designCol_le_restrictedGramDeviation (mem_insert_self j {k})
    (mem_insert_of_mem (mem_singleton_self k)) hjk).trans ?_
  exact A.restrictedGramDeviation_le_restrictedIsometryConstant (card_le_two)

/-- **Gershgorin bound for the Gram deviation.** For unit columns, `A_Sᵀ A_S - 1` has zero
diagonal and its row `j` has absolute sum `∑_{k ∈ S, k ≠ j} |⟪a_j, a_k⟫| ≤ μ₁(|S| - 1)`; it is
symmetric, so by the Schur test its operator norm is at most `μ₁(|S| - 1)`. -/
theorem restrictedGramDeviation_le_coherenceFunction {A : Matrix m ι ℝ} (S : Finset ι)
    (hcol : ∀ j ∈ S, ‖A.designCol j‖ = 1) :
    (A.restrictedGramDeviation S : ℝ) ≤ A.coherenceFunction (S.card - 1) := by
  set M : Matrix S S ℝ :=
    (A.submatrix id (Subtype.val : S → ι))ᵀ * A.submatrix id (Subtype.val : S → ι) - 1
  have hM (j k : S) : M j k = ⟪A.designCol j, A.designCol k⟫ - (1 : Matrix S S ℝ) j k :=
    transpose_submatrix_mul_submatrix_sub_one_apply A S j k
  -- the row sums: the diagonal entry vanishes, the others are inner products with other columns
  have hrow (j : S) : ∑ k, ‖M j k‖ ≤ A.coherenceFunction (S.card - 1) := by
    rw [← sum_erase_add _ _ (mem_univ j), hM j j, one_apply_eq, real_inner_self_eq_norm_sq,
      hcol j j.property, one_pow, sub_self, norm_zero, add_zero]
    have hT : ((univ : Finset S).erase j).map (Function.Embedding.subtype _) =
        S.erase j := by
      ext l
      simp only [mem_map, mem_erase, mem_univ, and_true, Function.Embedding.subtype_apply]
      exact ⟨fun ⟨l', hl', h⟩ ↦ h ▸ ⟨fun h' ↦ hl' (Subtype.ext h'), l'.property⟩,
        fun ⟨hl, hlS⟩ ↦ ⟨⟨l, hlS⟩, fun h ↦ hl (congrArg Subtype.val h), rfl⟩⟩
    have h := A.sum_norm_inner_designCol_le_coherenceFunction (s := S.card - 1)
      (notMem_erase (j : ι) S) (card_erase_of_mem j.property).le
    rw [← hT, sum_map] at h
    refine le_of_eq_of_le (sum_congr rfl fun k hk ↦ ?_) h
    rw [hM, one_apply_ne (ne_of_mem_erase hk).symm, sub_zero]
    rfl
  -- `M` is symmetric, so its column sums are its row sums
  have hcolsum (k : S) : ∑ j, ‖M j k‖ ≤ A.coherenceFunction (S.card - 1) := by
    refine le_of_eq_of_le (sum_congr rfl fun j _ ↦ ?_) (hrow k)
    rw [hM, hM, real_inner_comm]
    by_cases h : j = k
    · rw [h]
    · rw [one_apply_ne h, one_apply_ne (Ne.symm h)]
  rw [coe_restrictedGramDeviation]
  refine (l2_opNorm_le_sqrt_mul_of_row_col_sum_le M hrow hcolsum).trans_eq ?_
  exact Real.sqrt_mul_self (A.coherenceFunction_nonneg _)

/-- **Restricted isometry constants from the coherence function** (Foucart–Rauhut, Theorem 5.3):
for unit columns, `δₛ ≤ μ₁(s - 1)`. -/
theorem restrictedIsometryConstant_le_coherenceFunction_sub_one {A : Matrix m ι ℝ}
    (hcol : ∀ j, ‖A.designCol j‖ = 1) (s : ℕ) :
    A.restrictedIsometryConstant s ≤ A.coherenceFunction (s - 1) :=
  restrictedIsometryConstant_le_iff.2 fun S hS ↦
    (restrictedGramDeviation_le_coherenceFunction S fun j _ ↦ hcol j).trans
      (A.coherenceFunction_mono (Nat.sub_le_sub_right hS 1))

/-- For unit columns, `δ₁ = 0`: a single unit column is an isometry. -/
theorem restrictedIsometryConstant_one {A : Matrix m ι ℝ} (hcol : ∀ j, ‖A.designCol j‖ = 1) :
    A.restrictedIsometryConstant 1 = 0 :=
  le_antisymm ((restrictedIsometryConstant_le_coherenceFunction_sub_one hcol 1).trans_eq
    A.coherenceFunction_zero) (A.restrictedIsometryConstant_nonneg 1)

/-- For unit columns, `δ₂ = μ` (Foucart–Rauhut, Proposition 6.2). -/
theorem restrictedIsometryConstant_two {A : Matrix m ι ℝ} (hcol : ∀ j, ‖A.designCol j‖ = 1) :
    A.restrictedIsometryConstant 2 = A.coherence :=
  le_antisymm ((restrictedIsometryConstant_le_coherenceFunction_sub_one hcol 2).trans_eq
    A.coherenceFunction_one) A.coherence_le_restrictedIsometryConstant_two

/-- **Restricted isometry constants from coherence** (Foucart–Rauhut, Theorem 5.3 and
Proposition 6.2): for unit columns, `δ₁ = 0`, `δ₂ = μ` and `δₛ ≤ μ₁(s - 1)` for every `s`. -/
theorem restrictedIsometryConstant_le_coherenceFunction {A : Matrix m ι ℝ}
    (hcol : ∀ j, ‖A.designCol j‖ = 1) :
    A.restrictedIsometryConstant 1 = 0 ∧ A.restrictedIsometryConstant 2 = A.coherence ∧
      ∀ s, A.restrictedIsometryConstant s ≤ A.coherenceFunction (s - 1) :=
  ⟨restrictedIsometryConstant_one hcol, restrictedIsometryConstant_two hcol,
    restrictedIsometryConstant_le_coherenceFunction_sub_one hcol⟩

end Matrix
