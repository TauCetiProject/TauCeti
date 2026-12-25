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

For a real matrix `A` with columns `a_j` and a set `S` of column indices, let `G = A_Sᵀ A_S` be
the Gram matrix of the columns in `S`, with entries `G j k = ⟪a_j, a_k⟫`. The Gram deviation of
`S` is the operator norm `‖G - 1‖` of the difference of `G` from the identity, and the restricted
isometry constant `δₛ` is the largest Gram deviation over the sets `S` of at most `s` columns. The
coherence is `μ = max_{j ≠ k} |⟪a_j, a_k⟫|`, and `μ₁` is the `ℓ¹`-coherence function.

For unit columns `G` has diagonal `1`, so `G - 1` is a symmetric matrix with zero diagonal and
off-diagonal entries `⟪a_j, a_k⟫`, whose absolute row sums are at most `μ₁(|S| - 1)`; by the
Schur test `‖G - 1‖ ≤ μ₁(|S| - 1)`, which gives `δₛ ≤ μ₁(s - 1)`, `δ₁ = 0` and `δ₂ ≤ μ`.
Conversely, for every matrix and distinct `j, k ∈ S`, the inner product `⟪a_j, a_k⟫` is the
off-diagonal entry `(G - 1) j k`, and an entry of a matrix is at most its operator norm in
absolute value, so `|⟪a_j, a_k⟫| ≤ ‖G - 1‖`; taking `S = {j, k}` gives `μ ≤ δ₂`.

## Main results

* `Matrix.norm_inner_designCol_le_restrictedGramDeviation`: `|⟪a_j, a_k⟫|` is at most the Gram
  deviation of any set containing the distinct columns `j` and `k`.
* `Matrix.coherence_le_restrictedIsometryConstant_two`: `μ ≤ δ₂`, for every matrix.
* `Matrix.coherence_le_restrictedIsometryConstant`: `μ ≤ δₛ` for every `s ≥ 2`, for every matrix.
* `Matrix.restrictedGramDeviation_le_coherenceFunction`: for unit columns, the Gram deviation of
  `S` is at most `μ₁(|S| - 1)`.
* `Matrix.restrictedIsometryConstant_le_coherenceFunction_sub_one`: for unit columns,
  `δₛ ≤ μ₁(s - 1)`.
* `Matrix.hasRIP_coherenceFunction`: for unit columns, `A` has the restricted isometry property
  of order `s` with constant `μ₁(s - 1)`.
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
/-- The `(j, k)` entry of `G - 1`, the difference of the Gram matrix `G = A_Sᵀ A_S` of the
columns in `S` from the identity: the inner product `⟪a_j, a_k⟫` of the columns, minus `1` on the
diagonal. -/
theorem transpose_submatrix_mul_submatrix_sub_one_apply (A : Matrix m ι ℝ) (S : Finset ι)
    (j k : S) :
    ((A.submatrix id (Subtype.val : S → ι))ᵀ * A.submatrix id (Subtype.val : S → ι) -
      1 : Matrix S S ℝ) j k =
      ⟪A.designCol j, A.designCol k⟫ - (1 : Matrix S S ℝ) j k := by
  set B : Matrix m S ℝ := A.submatrix id Subtype.val
  have hB (i : S) : WithLp.toLp 2 (Bᵀ i) = A.designCol i := by
    ext
    simp [B]
  rw [Matrix.sub_apply, ← hB j, ← hB k, inner_matrix_col_col,
    conjTranspose_eq_transpose_of_trivial]

omit [Fintype ι] in
/-- The inner product of two distinct columns in `S` is at most the Gram deviation `‖G - 1‖` of
`S` in absolute value, for the Gram matrix `G = A_Sᵀ A_S`: it is the off-diagonal entry of
`G - 1` at these columns. -/
theorem norm_inner_designCol_le_restrictedGramDeviation (A : Matrix m ι ℝ) {S : Finset ι}
    {j k : ι} (hj : j ∈ S) (hk : k ∈ S) (hjk : j ≠ k) :
    ‖⟪A.designCol j, A.designCol k⟫‖ ≤ A.restrictedGramDeviation S := by
  have h := norm_apply_le_l2_opNorm
    ((A.submatrix id (Subtype.val : S → ι))ᵀ * A.submatrix id (Subtype.val : S → ι) -
      1 : Matrix S S ℝ) ⟨j, hj⟩ ⟨k, hk⟩
  rwa [transpose_submatrix_mul_submatrix_sub_one_apply,
    one_apply_ne fun h ↦ hjk (congrArg Subtype.val h), sub_zero,
    ← coe_restrictedGramDeviation] at h

/-- **The coherence is at most `δ₂`**: the inner product of two distinct columns `a_j`, `a_k` is
an off-diagonal entry of `G - 1` for the Gram matrix `G` of the two columns, so it is at most the
Gram deviation `‖G - 1‖ ≤ δ₂` in absolute value. No normalization of the columns is needed. -/
theorem coherence_le_restrictedIsometryConstant_two (A : Matrix m ι ℝ) :
    A.coherence ≤ A.restrictedIsometryConstant 2 := by
  refine (A.coherence_le_iff (A.restrictedIsometryConstant_nonneg 2)).2 fun j k hjk ↦ ?_
  refine (A.norm_inner_designCol_le_restrictedGramDeviation (mem_insert_self j {k})
    (mem_insert_of_mem (mem_singleton_self k)) hjk).trans ?_
  exact A.restrictedGramDeviation_le_restrictedIsometryConstant (card_le_two)

/-- The coherence is at most the restricted isometry constant `δₛ` of every order `s ≥ 2`, since
`μ ≤ δ₂` and `δₛ` is monotone in `s`. No normalization of the columns is needed. -/
theorem coherence_le_restrictedIsometryConstant (A : Matrix m ι ℝ) {s : ℕ} (hs : 2 ≤ s) :
    A.coherence ≤ A.restrictedIsometryConstant s :=
  A.coherence_le_restrictedIsometryConstant_two.trans (A.restrictedIsometryConstant_mono hs)

/-- If the columns of `A` indexed by `S` are unit vectors, their Gram deviation satisfies
`‖A_Sᵀ A_S - 1‖ ≤ μ₁(|S| - 1)`. -/
theorem restrictedGramDeviation_le_coherenceFunction {A : Matrix m ι ℝ} (S : Finset ι)
    (hcol : ∀ j ∈ S, ‖A.designCol j‖ = 1) :
    (A.restrictedGramDeviation S : ℝ) ≤ A.coherenceFunction (S.card - 1) := by
  set M : Matrix S S ℝ :=
    (A.submatrix id (Subtype.val : S → ι))ᵀ * A.submatrix id (Subtype.val : S → ι) - 1
  have hM (j k : S) : M j k = ⟪A.designCol j, A.designCol k⟫ - (1 : Matrix S S ℝ) j k :=
    transpose_submatrix_mul_submatrix_sub_one_apply A S j k
  -- the row sums: the diagonal entry vanishes, the others are inner products with other columns
  have hrow (j : S) : ∑ k, ‖M j k‖ ≤ A.coherenceFunction (S.card - 1) := by
    have hdiag : M j j = 0 := by simp [hM, hcol j j.property]
    rw [← sum_erase_add _ _ (mem_univ j), hdiag, norm_zero, add_zero]
    have h := A.sum_norm_inner_designCol_le_coherenceFunction (s := S.card - 1)
      (notMem_erase (j : ι) S) (card_erase_of_mem j.property).le
    rw [← sum_erase_attach _ j, ← univ_eq_attach] at h
    refine le_of_eq_of_le (sum_congr rfl fun k hk ↦ ?_) h
    rw [hM, one_apply_ne (ne_of_mem_erase hk).symm, sub_zero]
  have hM_herm : M.IsHermitian := by
    simpa only [M, conjTranspose_eq_transpose_of_trivial] using
      (isHermitian_conjTranspose_mul_self (A.submatrix id (Subtype.val : S → ι))).sub
        isHermitian_one
  rw [coe_restrictedGramDeviation]
  exact hM_herm.l2_opNorm_le_of_row_sum_le (A.coherenceFunction_nonneg _) hrow

/-- **Restricted isometry constants from the coherence function** (Foucart–Rauhut, Theorem 5.3):
for unit columns, `δₛ ≤ μ₁(s - 1)`. -/
theorem restrictedIsometryConstant_le_coherenceFunction_sub_one {A : Matrix m ι ℝ}
    (hcol : ∀ j, ‖A.designCol j‖ = 1) (s : ℕ) :
    A.restrictedIsometryConstant s ≤ A.coherenceFunction (s - 1) :=
  restrictedIsometryConstant_le_iff.2 fun S hS ↦
    (restrictedGramDeviation_le_coherenceFunction S fun j _ ↦ hcol j).trans
      (A.coherenceFunction_mono (Nat.sub_le_sub_right hS 1))

/-- For unit columns, `A` has the restricted isometry property of order `s` with constant
`μ₁(s - 1)`: `(1 - μ₁(s - 1)) ‖x‖² ≤ ‖A x‖² ≤ (1 + μ₁(s - 1)) ‖x‖²` for every `s`-sparse `x`
(Foucart–Rauhut, Theorem 5.3). -/
theorem hasRIP_coherenceFunction {A : Matrix m ι ℝ} (hcol : ∀ j, ‖A.designCol j‖ = 1) (s : ℕ) :
    A.HasRIP s (A.coherenceFunction (s - 1)) :=
  (A.hasRIP_restrictedIsometryConstant s).mono le_rfl
    (restrictedIsometryConstant_le_coherenceFunction_sub_one hcol s)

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
