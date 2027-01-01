/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, Claude Fable 5, Codex
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Idempotents
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular
import TauCeti.LinearAlgebra.Matrix.Determinant.SeparatingRows
import TauCeti.LinearAlgebra.Matrix.Rank.Block
import TauCeti.LinearAlgebra.Matrix.Rank.ERank
import TauCeti.LinearAlgebra.Matrix.RowCol
import TauCeti.LinearAlgebra.Span.UnitsSMul
import TauCeti.RingTheory.Idempotents.Combination

/-!
# Matrix rank

This file records general results relating matrix rank to the corresponding linear maps,
minors and change of scalars. In particular, over an integral domain a finite family of
rows is linearly independent exactly when one of its maximal minors is nonzero, and over a field
the rank is the largest size of a nonzero minor. Over a star-ordered field, the source of `A`
splits into the kernel of `A` and the range of its conjugate transpose `Aᴴ`; read in a basis, this
splits a space into the common kernel and the sum of the ranges of a family of operators that are
self-adjoint for the Hermitian form making the basis orthonormal.

## Main results

* `LinearIndependent.exists_det_submatrix_ne_zero` selects a nonzero maximal minor from
  finitely many independent rows over a nontrivial commutative ring, with arbitrary columns.
  `LinearIndependent.exists_det_submatrix_ne_zero_of_col` is the same for independent columns.
* `Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero`: over an integral domain, the
  rows are linearly independent exactly when some maximal minor is nonzero.
* `LinearIndependent.exists_subset_range_det_submatrix_ne_zero`: over a nontrivial commutative ring,
  for finitely many independent rows, independent columns are part of a nonzero maximal minor.
* `Matrix.linearIndependent_row_of_map`: row independence over a domain lifts along every ring
  homomorphism of domains, such as a reduction `ℤ → ZMod ℓ`.
* `Matrix.le_rank_iff_exists_det_submatrix_ne_zero` and
  `Matrix.rank_le_iff_forall_det_submatrix_eq_zero`: over a field, the rank is at least `p`
  exactly when some `p × p` minor is nonzero, and at most `p` exactly when every
  `(p + 1) × (p + 1)` minor vanishes, also with rows and columns chosen by arbitrary functions
  (`Matrix.rank_le_iff_forall_det_submatrix_eq_zero'`).
* `Matrix.finrank_ker_mulVecLin` and `Matrix.finrank_ker_mulVecLin_of_linearIndependent_rows`: the
  kernel dimension of a matrix over a field (in general, and with independent rows).
* `Matrix.finrank_ker_mulVecLin_map`: the kernel dimension is unchanged by a homomorphism of fields
  applied to the entries.
* `Matrix.finrank_ker_mulVecLin_le_card`: the kernel dimension of a matrix over a field is at most
  its number of columns.
* `Matrix.rank_eq_of_ker_mulVecLin_eq`: over a field, matrices with the same kernel have the same
  rank; conversely, rows of a matrix with the same rank as the matrix cut out its kernel
  (`Matrix.ker_mulVecLin_submatrix_eq_of_rank_eq`).
* `Matrix.submatrix_mulVec_eq_zero_iff_of_rank_le_of_linearIndependent`: over a commutative ring `R`
  with a faithful algebra that is a field `K`, finitely many independent rows, at least as many as
  the rank over `K`, kill the same vectors over `R` as the matrix.
* `Matrix.ker_mulVecLin_eq_span_of_dotProduct_eq_zero`: for an independent family `x` orthogonal
  to the independent rows of a matrix `A`, with complementary sizes, the kernel of `A` is the span
  of `x`.
* `Matrix.rank_map`: the rank is unchanged by a homomorphism of fields applied to the entries.
* `Matrix.rank_eq_card_iff_det_ne_zero`: over an integral domain, a square matrix has full rank
  exactly when its determinant is nonzero.
* `Matrix.rank_mul_eq_left_of_mul_mul_eq_self`: for an inner inverse `D` of `A` (`A D A = A`),
  the product `A D` has the rank of `A`.
* `Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card`,
  `Matrix.isUnit_mul_conjTranspose_self_iff_rank_eq_card`: over a star-ordered field, `Fᴴ * F` is
  invertible exactly when `F` has full column rank, and `G * Gᴴ` exactly when `G` has full row
  rank.
* `Matrix.le_rank_map_intCast_of_isUnit_submatrix`: an integer matrix with a square submatrix of
  size `t` invertible over some field, such as `ZMod p`, has rank at least `t` over every field of
  characteristic zero.
* `Matrix.ker_mulVecLin_transpose_mul_diagonal_mul` and
  `Matrix.rank_transpose_mul_diagonal_mul`: positive diagonal weights preserve the kernel and
  rank of a Gram matrix over a linearly ordered ring and field, respectively.
* `Matrix.isCompl_ker_mulVecLin_transpose_mul_diagonal_range_map`: the weighted transpose kernel
  and column range of a matrix over a linearly ordered field remain complementary after mapping
  its entries to any field.
* `Matrix.linearIndependent_map_algebraMap_row_iff`: row independence is unchanged by a faithful
  scalar extension to a domain.
* `Matrix.linearIndependent_rat_row_iff`: the case of integer matrices extended to `ℚ`.
* `Matrix.rank_eq_card_iff_vecMul_injective` characterizes full row rank by injectivity of right
  multiplication by the matrix.
* `Matrix.rank_eq_card_iff_mulVec_injective` characterizes full column rank by injectivity of
  matrix-vector multiplication.
* `Matrix.finite_of_mulVec_surjective`: over a semiring with the rank condition, a matrix whose
  `mulVec` is surjective has finitely many rows.
* `Matrix.card_le_card_of_mul_eq_one`: over a semiring with the rank condition, a matrix with a left
  inverse has at least as many rows as columns.
* `Matrix.mulVec_surjective_iff_linearIndependent_row`: over a field, `A.mulVec` is surjective
  exactly when the rows of `A` are linearly independent.
* `Matrix.toLin_surjective_iff_linearIndependent_row`: the same surjectivity criterion in any
  pair of finite bases, using `Matrix.repr_toLin`.
* `Matrix.rank_left_factor_eq` and `Matrix.range_left_factor_eq`: an exact-rank
  factorization gives a full-column-rank left factor with the same column range.
* `Matrix.rank_right_factor_eq`: an exact-rank factorization gives a full-row-rank right factor.
* `Matrix.rank_mul_eq_right_of_rank_eq_card`: left multiplication by a full-column-rank matrix
  preserves rank.
* `LinearMap.rank_toMatrix`: the rank of the matrix of a linear map is the dimension of its range.
* `TauCeti.natCard_matrix_rank_eq_natCard_linearMap_finrank_range`: right multiplication by the
  transpose identifies the counts of matrices and coordinate linear maps of a given rank.
* `LinearMap.finrank_range_eq_of_toMatrix_eq_transpose`: over a field, maps with transposed
  matrices have ranges of the same dimension.
* `Matrix.natCard_range_mulVec_eq_pow_rank`: the column space of a matrix over a field `K` has
  `|K| ^ rank` elements.
* `Matrix.rank_conjAct_smul` and `Matrix.rank_neg`: conjugation by an invertible matrix and
  negation preserve the rank.
* `Matrix.rank_eq_of_apply_eq_mul_mul`: multiplying the rows and the columns by units preserves
  the rank.
* `Matrix.rank_mul_inv_sub_one` and `Matrix.finrank_range_mulVecLin_sub_mulVecLin`: for an
  invertible `h`, the displacement `A h⁻¹ - 1` has the rank of the difference `A - h`, as a matrix
  and as a linear map.
* `Matrix.rank_mul_sub_one_comm`: for an invertible `X`, the displacements `X Y - 1` and `Y X - 1`
  have the same rank.
* `Matrix.rank_add_le`: over a field, the rank of a sum is at most the sum of the ranks.
* `Matrix.cRank_sum_vecMulVec_le`: over a commutative semiring with the strong rank condition (with
  no finiteness assumption on row or column index types), the cardinal rank of a finite sum of outer
  products `vecMulVec (u i) (v i)` is at most the number of terms.
* `Matrix.cRank_eq_lift_mk_of_diag_ne_zero_of_offDiag_eq_zero`: over a semiring with the strong rank
  condition and right cancellation of nonzero elements, a square matrix with nonzero diagonal
  entries and zero off-diagonal entries has cardinal rank equal to the lifted cardinality of its
  index type.
* `Matrix.rank_vecMulVec_eq_one_of_isUnit`: a rank-one product `vecMulVec w v` with a unit entry
  has rank exactly one.
* `Matrix.IsIdempotentElem.rank_one_sub_add_rank`, `Matrix.IsIdempotentElem.rank_add` and
  `Matrix.OrthogonalIdempotents.rank_sum`: over a field, the ranks of `e` and `1 - e` add up to
  the size of the matrix, and the rank of a sum of orthogonal idempotent matrices is the sum of
  their ranks.
* `Matrix.OrthogonalIdempotents.card_le_card`: there are at most `n` nonzero orthogonal idempotents
  in the `n × n` matrices over a field.
* `Matrix.OrthogonalIdempotents.rank_sum_smul`: over a field, the rank of a linear combination of
  orthogonal idempotent matrices is the sum of the ranks of those with nonzero coefficient.
* `Matrix.rank_conjTranspose_of_field` and
  `Matrix.rank_mul_conjTranspose_self_sub_mul_conjTranspose_self_le`: over a field with a star ring
  structure, the conjugate transpose preserves the rank and `rank (X Xᴴ - Y Yᴴ) ≤ 2 * rank (X - Y)`.
* `Matrix.rank_eq_zero_iff`: over a domain with the strong rank condition, a matrix with finitely
  many columns has rank zero exactly when it is zero.
* `Matrix.exists_eq_mul_fin_rank`: a rectangular matrix factors through `Fin A.rank`.
* `Matrix.exists_eq_mul_of_rank_le` and `Matrix.rank_le_iff_exists_eq_mul`: a matrix has rank at
  most `r` exactly when it factors through `Fin r`.
* `Matrix.rank_le_iff_exists_mul_mul_eq`: over a field, `A'.rank ≤ A.rank` iff
  `U' * A * U = A'` for some matrices `U'` and `U`.
* `Matrix.isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose`: over a star-ordered field the
  kernel of `A` and the range of `Aᴴ` are complementary, and
  `Matrix.isCompl_iInf_ker_mulVecLin_iSup_range_mulVecLin_conjTranspose` is the same for a finite
  family of matrices.
* `LinearMap.isCompl_iInf_ker_iSup_range_of_isHermitian_toMatrix`: a finite family of
  endomorphisms with Hermitian matrices in a common basis splits the space into their common kernel
  and the sum of their ranges.

-/

public section

namespace Matrix

/-- **The kernel shrinks**: let `β, δ` satisfy the isotropy relation `βᴴ δ + δᴴ β = 0`, and let
`w` be in the kernel of `δ` with `(β w)ᵢ ≠ 0`. Replacing the `i`-th row of `δ` by `c` times the
`i`-th row of `β`, for `c ≠ 0`, gives a matrix whose kernel is strictly contained in that of `δ`. -/
theorem ker_mulVecLin_row_replacement_lt {K p q : Type*} [CommRing K] [IsDomain K] [StarRing K]
    [Fintype p] [DecidableEq p] [Fintype q] {β δ : Matrix p q K} (hiso : βᴴ * δ + δᴴ * β = 0)
    {w : q → K}
    (hw : δ *ᵥ w = 0) {i : p} (hi : (β *ᵥ w) i ≠ 0) {c : K} (hc : c ≠ 0) :
    LinearMap.ker ((1 - single i i (1 : K)) * δ + c • single i i (1 : K) * β).mulVecLin <
      LinearMap.ker δ.mulVecLin := by
  -- The isotropy relation, tested on `w` and a vector `v`.
  have hiso_v (v : q → K) : star (β *ᵥ w) ⬝ᵥ (δ *ᵥ v) + star (δ *ᵥ w) ⬝ᵥ (β *ᵥ v) = 0 := by
    have h := congrArg (fun M ↦ star w ⬝ᵥ (M *ᵥ v)) hiso
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, dotProduct_add, dotProduct_mulVec,
      ← star_mulVec, Matrix.zero_mulVec, dotProduct_zero] at h
    rwa [← dotProduct_mulVec, ← dotProduct_mulVec] at h
  have hmulVec (v : q → K) : ((1 - single i i (1 : K)) * δ + c • single i i (1 : K) * β) *ᵥ v =
      δ *ᵥ v - Function.update (0 : p → K) i ((δ *ᵥ v) i) +
        Function.update (0 : p → K) i (c * (β *ᵥ v) i) := by
    simp [Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, single_mulVec]
  refine lt_iff_le_and_exists_mem_notMem.mpr ⟨fun v hv ↦ ?_, w, by simpa using hw, fun hw' ↦ ?_⟩
  · simp only [LinearMap.mem_ker, mulVecLin_apply, hmulVec] at hv ⊢
    -- Off `i` the new matrix agrees with `δ`, and at `i` it reads `c (β v)ᵢ`.
    have hoff (m : p) (hm : m ≠ i) : (δ *ᵥ v) m = 0 := by
      simpa [Function.update_apply, hm] using congrFun hv m
    have hβv : (β *ᵥ v) i = 0 := by
      simpa [hc] using congrFun hv i
    -- So `δ v` is supported at `i`, and the isotropy relation with `w` kills its value there.
    have hδv : δ *ᵥ v = Pi.single i ((δ *ᵥ v) i) := by
      ext m
      by_cases hm : m = i
      · subst hm; simp
      · simp [hoff m hm, hm]
    have h := hiso_v v
    rw [hw, star_zero, zero_dotProduct, add_zero, hδv, dotProduct_single, Pi.star_apply,
      mul_eq_zero, star_eq_zero] at h
    rw [hδv, h.resolve_left hi, Pi.single_zero]
  · simp only [LinearMap.mem_ker, mulVecLin_apply, hmulVec, hw] at hw'
    simpa [hc, hi] using congrFun hw' i

/-- A matrix supported at a single entry has rank at most one. -/
theorem rank_single_le_one.{u} {R : Type u} {m n : Type*} [CommSemiring R]
    [DecidableEq m] [DecidableEq n]
    (i : m) (j : n) (a : R) : (single i j a).rank ≤ 1 := by
  have hspan : Submodule.span R (Set.range (single i j a).col) ≤
      Submodule.span R {Pi.single i a} := by
    rw [Submodule.span_le, Set.range_subset_iff]
    intro k
    rw [← row_transpose, transpose_single, row_single, Pi.single_apply]
    split_ifs
    · exact Submodule.subset_span (Set.mem_singleton _)
    · exact Submodule.zero_mem _
  rw [← finrank_span_range_col]
  apply Module.finrank_le_of_rank_le
  rw [Nat.cast_one]
  refine (Submodule.rank_mono hspan).trans ?_
  rw [← LinearMap.range_toSpanSingleton, ← Cardinal.lift_le.{u}]
  simpa only [CommSemiring.rank_self, Cardinal.lift_one] using
    lift_rank_range_le (LinearMap.toSpanSingleton R (m → R) (Pi.single i a))

/-- The difference of matrices that agree outside one column has rank at most one. -/
theorem rank_sub_le_one_of_col_eq {R m n : Type*} [CommRing R] [StrongRankCondition R]
    [Finite n] (A B : Matrix m n R) (j : n)
    (h : ∀ k ≠ j, A.col k = B.col k) : (A - B).rank ≤ 1 := by
  classical
  have hsub : A - B = vecMulVec (fun i ↦ A i j - B i j) (fun k ↦ if k = j then 1 else 0) := by
    ext i k
    by_cases hk : k = j
    · subst k
      simp [vecMulVec_apply]
    · have heq : A i k = B i k := congrFun (h k hk) i
      simp [vecMulVec_apply, hk, heq]
  rw [hsub]
  exact rank_vecMulVec_le _ _

/-- The difference of matrices that agree outside one row has rank at most one. -/
theorem rank_sub_le_one_of_row_eq {R m n : Type*} [CommRing R] [StrongRankCondition R]
    [Finite n] (A B : Matrix m n R) (i : m)
    (h : ∀ k ≠ i, A.row k = B.row k) : (A - B).rank ≤ 1 := by
  classical
  have hsub : A - B = vecMulVec (fun k ↦ if k = i then 1 else 0) (fun j ↦ A i j - B i j) := by
    ext k j
    by_cases hk : k = i
    · subst k
      simp [vecMulVec_apply]
    · have heq : A k j = B k j := congrFun (h k hk) j
      simp [vecMulVec_apply, hk, heq]
  rw [hsub]
  exact rank_vecMulVec_le _ _

/-- A rank-one product `vecMulVec w v` with a unit entry has rank exactly one. -/
theorem rank_vecMulVec_eq_one_of_isUnit {R m n : Type*} [CommRing R] [StrongRankCondition R]
    [Finite n] {w : m → R} {v : n → R} {i : m} {j : n} (h : IsUnit (vecMulVec w v i j)) :
    (vecMulVec w v).rank = 1 := by
  refine le_antisymm (rank_vecMulVec_le w v) ?_
  have hsub :=
    rank_submatrix_le_of_finite_width (vecMulVec w v) (fun _ : Unit ↦ i) fun _ : Unit ↦ j
  rwa [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (by simpa [det_unique] using h)),
    Fintype.card_unit] at hsub

section LinearIndependent

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Finite n]

/-- Over a nontrivial commutative ring, a finite family of independent rows has a nonzero
maximal minor, even if the set of columns is infinite. -/
theorem _root_.LinearIndependent.exists_det_submatrix_ne_zero {m n R : Type*} [Fintype m]
    [DecidableEq m] [CommRing R] [Nontrivial R] {A : Matrix m n R}
    (h : LinearIndependent R A.row) : ∃ e : m ↪ n, (A.submatrix id e).det ≠ 0 := by
  obtain ⟨N, hN, hcol⟩ := exists_det_ne_zero_cols_of_forall_dotProduct_eq_zero
    (Set.range A.col) fun t ht ↦ by
      apply vecMul_injective_iff.mpr h
      simp only [zero_vecMul]
      exact funext fun j ↦ ht _ ⟨j, rfl⟩
  choose g hg using hcol
  have he : A.submatrix id g = N := by
    ext i j
    exact congrFun (hg j) i
  rw [← he] at hN
  exact ⟨⟨g, injective_col_indices_of_det_submatrix_ne_zero hN⟩, hN⟩

/-- Over a nontrivial commutative ring, a finite family of independent columns has a nonzero
maximal minor, even if the set of rows is infinite. -/
theorem _root_.LinearIndependent.exists_det_submatrix_ne_zero_of_col {m n R : Type*} [Fintype n]
    [DecidableEq n] [CommRing R] [Nontrivial R] {A : Matrix m n R}
    (h : LinearIndependent R A.col) : ∃ e : n ↪ m, (A.submatrix e id).det ≠ 0 := by
  rw [← row_transpose] at h
  obtain ⟨e, he⟩ := h.exists_det_submatrix_ne_zero
  exact ⟨e, by simpa using (det_transpose _).trans_ne he⟩

omit [Fintype m] [DecidableEq m] in
/-- The rows of a matrix over `R` are linearly independent over a domain `S` containing `R`
exactly when they are linearly independent over `R`. -/
theorem linearIndependent_map_algebraMap_row_iff {S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [FaithfulSMul R S] [IsDomain S] {A : Matrix m n R} :
    LinearIndependent S (A.map (algebraMap R S)).row ↔ LinearIndependent R A.row :=
  -- The rows of `A.map (algebraMap R S)` are the rows of `A` mapped entrywise (`row_map`).
  linearIndependent_algebraMap_comp_iff

/-- Over an integral domain, the rows of a matrix are linearly independent exactly when some
maximal minor is nonzero. -/
theorem linearIndependent_row_iff_exists_det_submatrix_ne_zero [CommRing R] [IsDomain R]
    {A : Matrix m n R} :
    LinearIndependent R A.row ↔ ∃ e : m ↪ n, (A.submatrix id e).det ≠ 0 := by
  refine ⟨fun h ↦ h.exists_det_submatrix_ne_zero, fun ⟨e, he⟩ ↦ ?_⟩
  -- Over the fraction field, the selected columns restrict the rows to an invertible matrix.
  let K := FractionRing R
  let B := A.map (algebraMap R K)
  have hdet : (B.submatrix id e).det ≠ 0 :=
    (det_submatrix_map_ne_zero_iff (IsFractionRing.injective R K)).mpr he
  have hrow : LinearMap.funLeft K K e ∘ B.row = (B.submatrix id e).row := by
    ext i j
    simp
  apply (linearIndependent_map_algebraMap_row_iff (S := K)).mp
  apply LinearIndependent.of_comp (LinearMap.funLeft K K e)
  rw [hrow]
  exact linearIndependent_rows_of_det_ne_zero hdet

/-- **Column extension.** For a matrix with finitely many rows, linearly independent over a
nontrivial commutative ring, every linearly independent set of columns lies among the columns of a
nonzero maximal minor, even if the set of all columns is infinite. -/
theorem _root_.LinearIndependent.exists_subset_range_det_submatrix_ne_zero {m n R : Type*}
    [Fintype m] [DecidableEq m] [CommRing R] [Nontrivial R] {A : Matrix m n R}
    (hA : LinearIndependent R A.row) {s : Set n} (hs : LinearIndepOn R A.col s) :
    ∃ e : m ↪ n, s ⊆ Set.range e ∧ (A.submatrix id e).det ≠ 0 := by
  induction s, hs.linearIndependent.finite using Set.Finite.induction_on with
  | empty => simpa using hA.exists_det_submatrix_ne_zero
  | @insert k s h _ ih =>
    obtain ⟨e, hse, he⟩ := ih (hs.mono (Set.subset_insert k s))
    -- By Cramer's rule and independence, the column `k` can replace a column `e l` outside `s`.
    obtain ⟨l, hl, hdet⟩ : ∃ l, e l ∉ s ∧ (A.submatrix id e).cramer (A.col k) l ≠ 0 := by
      by_contra! h0
      refine he (hs.eq_zero_of_smul_mem_span (Set.mem_insert k s) _ ?_)
      simp only [Set.insert_sdiff_self_of_notMem h, ← mulVec_cramer, mulVec_eq_sum, op_smul_eq_smul]
      refine Submodule.sum_mem _ fun l _ ↦ ?_
      by_cases hl : e l ∈ s
      · rw [← congrFun (col_def _) l, col_submatrix_eq_comp, Function.comp_id]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem A.col hl))
      · simp [h0 l hl]
    have hu : (A.submatrix id (Function.update e l k)).det ≠ 0 := by
      simpa [← updateCol_submatrix_eq_submatrix_update, cramer_apply, col_apply'] using hdet
    exact ⟨⟨_, injective_col_indices_of_det_submatrix_ne_zero hu⟩, Set.insert_subset
      ⟨l, Function.update_self ..⟩ fun j hj ↦ (hse hj).imp fun a ha ↦
        (Function.update_of_ne (fun hal ↦ hl (by rwa [← hal, ha])) ..).trans ha, hu⟩

omit [Fintype m] [DecidableEq m] in
/-- **Row independence lifts along a ring homomorphism of domains.** If the rows of `A.map f` are
linearly independent over `S`, then the rows of `A` are linearly independent over `R`, for every
ring homomorphism `f`, injective or not (for instance the reduction `ℤ → ZMod ℓ`): a nonzero
maximal minor of `A.map f` lifts to a nonzero maximal minor of `A` on the same columns.
`Matrix.linearIndependent_map_algebraMap_row_iff` is the converse for a faithful scalar extension
to a domain. -/
theorem linearIndependent_row_of_map {S : Type*} [Finite m] [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] (f : R →+* S) {A : Matrix m n R}
    (h : LinearIndependent S (A.map f).row) : LinearIndependent R A.row := by
  have := Fintype.ofFinite m
  classical
  obtain ⟨e, he⟩ := linearIndependent_row_iff_exists_det_submatrix_ne_zero.1 h
  exact linearIndependent_row_iff_exists_det_submatrix_ne_zero.2
    ⟨e, det_submatrix_ne_zero_of_map f he⟩

omit [Fintype m] [DecidableEq m] [Finite n] in
/-- **Rank and minors.** Over a field, a matrix has rank at least `p` exactly when one of its
`p × p` minors is nonzero. -/
theorem le_rank_iff_exists_det_submatrix_ne_zero {K : Type*} [Field K] [Finite m] [Finite n]
    {A : Matrix m n K} {p : ℕ} :
    p ≤ A.rank ↔ ∃ (r : Fin p ↪ m) (c : Fin p ↪ n), (A.submatrix r c).det ≠ 0 := by
  refine ⟨fun hp ↦ ?_, fun ⟨r, c, h⟩ ↦ ?_⟩
  · -- Choose `p` linearly independent rows, then a nonzero maximal minor among them.
    obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.row
    have : Finite κ := Finite.of_injective a ha
    have : Fintype κ := Fintype.ofFinite κ
    have hcard : A.rank = Fintype.card κ := by
      rw [linearIndependent_iff_card_eq_finrank_span.1 hli, Set.finrank, hspan,
        finrank_span_range_row]
    let r : Fin p ↪ m :=
      ((Fin.castLEEmb (hcard ▸ hp)).trans (Fintype.equivFin κ).symm.toEmbedding).trans ⟨a, ha⟩
    -- The rows of `A.submatrix r id` are the rows `A.row (r i)`.
    have hr : LinearIndependent K (A.submatrix r id).row :=
      hli.comp _ (Fin.castLEEmb _ |>.trans (Fintype.equivFin κ).symm.toEmbedding).injective
    obtain ⟨c, hc⟩ := linearIndependent_row_iff_exists_det_submatrix_ne_zero.1 hr
    exact ⟨r, c, by rwa [submatrix_submatrix] at hc⟩
  · classical
    simpa [rank_of_det_ne_zero h] using rank_submatrix_le_of_finite_width A r c

omit [Fintype m] [DecidableEq m] [Finite n] in
/-- Over a field, a matrix has rank at most `p` exactly when all of its `(p + 1) × (p + 1)` minors
vanish. -/
theorem rank_le_iff_forall_det_submatrix_eq_zero {K : Type*} [Field K] [Finite m] [Finite n]
    {A : Matrix m n K} {p : ℕ} :
    A.rank ≤ p ↔ ∀ (r : Fin (p + 1) ↪ m) (c : Fin (p + 1) ↪ n), (A.submatrix r c).det = 0 := by
  rw [← not_lt, Nat.lt_iff_add_one_le, le_rank_iff_exists_det_submatrix_ne_zero]
  simp only [not_exists, ne_eq, not_not]

omit [Fintype m] [DecidableEq m] [Finite n] in
/-- Over a field, a matrix has rank at most `p` exactly when all of its `(p + 1) × (p + 1)` minors
vanish, the rows and columns of a minor being chosen by arbitrary functions. Minors on repeated
rows or columns vanish anyway, so this is `Matrix.rank_le_iff_forall_det_submatrix_eq_zero` in
the form of the generators of a determinantal ideal. -/
theorem rank_le_iff_forall_det_submatrix_eq_zero' {K : Type*} [Field K] [Finite m] [Finite n]
    {A : Matrix m n K} {p : ℕ} :
    A.rank ≤ p ↔ ∀ (r : Fin (p + 1) → m) (c : Fin (p + 1) → n), (A.submatrix r c).det = 0 := by
  rw [rank_le_iff_forall_det_submatrix_eq_zero]
  exact ⟨fun h r c ↦ by_contra fun hne ↦
    hne (h ⟨r, injective_row_indices_of_det_submatrix_ne_zero hne⟩
      ⟨c, injective_col_indices_of_det_submatrix_ne_zero hne⟩), fun h r c ↦ h r c⟩

omit [Fintype m] [DecidableEq m] [Finite n] in
/-- Mapping the entries of a matrix into a field can only decrease its rank compared to a
field-valued coefficient map with a smaller kernel. -/
theorem rank_map_le_rank_map_of_ker_le {K L : Type*} [CommRing R] [Field K] [Field L]
    [Finite m] [Finite n] (A : Matrix m n R) (f : R →+* K) (g : R →+* L)
    (hker : RingHom.ker g ≤ RingHom.ker f) : (A.map f).rank ≤ (A.map g).rank := by
  refine rank_le_iff_forall_det_submatrix_eq_zero.mpr fun r c => ?_
  have h := rank_le_iff_forall_det_submatrix_eq_zero.mp le_rfl r c
  rw [← g.map_det_submatrix] at h
  rw [← f.map_det_submatrix]
  exact RingHom.mem_ker.mp (hker (RingHom.mem_ker.mpr h))

omit [Fintype m] [DecidableEq m] [Finite n] in
/-- **Integer rank witnesses.** If a square submatrix of size `t` of an integer matrix becomes
invertible over some field `S`, for instance `ZMod p` for a prime `p`, then the matrix has rank at
least `t` over every field of characteristic zero. -/
theorem le_rank_map_intCast_of_isUnit_submatrix {K S : Type*} [Field K] [CharZero K] [Field S]
    [Finite m] [Finite n] (A : Matrix m n ℤ) {t : ℕ} (e : Fin t → m) (c : Fin t → n)
    (h : IsUnit ((A.map (Int.castRingHom S)).submatrix e c)) :
    t ≤ (A.map (Int.castRingHom K)).rank :=
  calc t = ((A.map (Int.castRingHom S)).submatrix e c).rank := by
        rw [rank_of_isUnit _ h, Fintype.card_fin]
    _ ≤ (A.map (Int.castRingHom S)).rank := rank_submatrix_le_of_finite_width _ _ _
    _ ≤ (A.map (Int.castRingHom K)).rank := by
      refine rank_map_le_rank_map_of_ker_le _ _ _ ?_
      rw [(RingHom.injective_iff_ker_eq_bot _).1 (Int.cast_injective (α := K))]
      exact bot_le

omit [Fintype m] [DecidableEq m] [Finite n] in
/-- The rank of a matrix over a field is unchanged by applying a homomorphism to another field to
its entries, since the images of its minors are the minors of its image. -/
theorem rank_map {K L : Type*} [Field K] [Field L] [Finite m] [Finite n] (A : Matrix m n K)
    (φ : K →+* L) : (A.map φ).rank = A.rank :=
  eq_of_forall_le_iff fun p ↦ by
    simp only [le_rank_iff_exists_det_submatrix_ne_zero, det_submatrix_map_ne_zero_iff φ.injective]

omit [Fintype m] [DecidableEq m] in
/-- The rows of an integer matrix are linearly independent over `ℚ` exactly when they are linearly
independent over `ℤ`. -/
theorem linearIndependent_rat_row_iff {A : Matrix m n ℤ} :
    LinearIndependent ℚ (A.map ((↑) : ℤ → ℚ)).row ↔ LinearIndependent ℤ A.row :=
  linearIndependent_map_algebraMap_row_iff

end LinearIndependent

section KernelDimension

/-- **Rank-nullity for a matrix over a field.** The kernel of `A.mulVecLin` has dimension equal to
its number of columns minus its rank. -/
theorem finrank_ker_mulVecLin {K m ι : Type*} [Field K] [Fintype ι] (A : Matrix m ι K) :
    Module.finrank K (LinearMap.ker A.mulVecLin) = Fintype.card ι - A.rank := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at h
  omega

/-- A homomorphism of fields, applied to the entries, preserves the dimension of the kernel of a
matrix. -/
theorem finrank_ker_mulVecLin_map {K L m ι : Type*} [Field K] [Field L] [Finite m] [Fintype ι]
    (A : Matrix m ι K) (φ : K →+* L) :
    Module.finrank L (LinearMap.ker (A.map φ).mulVecLin) =
      Module.finrank K (LinearMap.ker A.mulVecLin) := by
  rw [finrank_ker_mulVecLin, finrank_ker_mulVecLin, rank_map]

/-- Over a field, two matrices with the same column index type (possibly different row types)
and the same kernel have the same rank. -/
theorem rank_eq_of_ker_mulVecLin_eq {K m m' ι : Type*} [Field K] [Fintype ι] {A : Matrix m ι K}
    {B : Matrix m' ι K} (h : LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin) :
    A.rank = B.rank := by
  have hA := A.finrank_ker_mulVecLin
  rw [h, B.finrank_ker_mulVecLin] at hA
  have := A.rank_le_card_width
  have := B.rank_le_card_width
  omega

/-- Over a field, rows of a matrix `A` with the same rank as `A` cut out the kernel of `A`. -/
theorem ker_mulVecLin_submatrix_eq_of_rank_eq {K m m' ι : Type*} [Field K] [Fintype ι]
    {A : Matrix m ι K} {P : m' → m} (h : (A.submatrix P id).rank = A.rank) :
    LinearMap.ker (A.submatrix P id).mulVecLin = LinearMap.ker A.mulVecLin := by
  refine (Submodule.eq_of_le_of_finrank_eq (fun v hv ↦ ?_) ?_).symm
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    -- Selecting the rows `P` is precomposing with `P`.
    simpa [hv] using submatrix_mulVec_equiv A v P (Equiv.refl _)
  · rw [finrank_ker_mulVecLin, finrank_ker_mulVecLin, h]

/-- Let `R` be a commutative ring and `K` a field that is a faithful `R`-algebra. If finitely many
rows `ρ` of a matrix `A` over `R` are linearly independent over `R` and at least as many as the rank
of `A` over `K`, then they kill the same vectors over `R` as `A`. -/
theorem submatrix_mulVec_eq_zero_iff_of_rank_le_of_linearIndependent {R m κ ι K : Type*}
    [CommRing R] [Fintype m] [Fintype ι] [Field K] [Algebra R K] [FaithfulSMul R K]
    {A : Matrix κ ι R} {ρ : m → κ} (hrank : (A.map (algebraMap R K)).rank ≤ Fintype.card m)
    (hρ : LinearIndependent R (A.submatrix ρ id).row) (v : ι → R) :
    A.submatrix ρ id *ᵥ v = 0 ↔ A *ᵥ v = 0 := by
  have hρK : LinearIndependent K ((A.map (algebraMap R K)).submatrix ρ id).row := by
    simpa only [submatrix_map] using linearIndependent_map_algebraMap_row_iff.2 hρ
  have hker := ker_mulVecLin_submatrix_eq_of_rank_eq (A := A.map (algebraMap R K)) (P := ρ) <|
    (rank_submatrix_le_of_finite_width _ _ _).antisymm (hrank.trans_eq hρK.rank_matrix.symm)
  have h := SetLike.ext_iff.1 hker (algebraMap R K ∘ v)
  simpa only [LinearMap.mem_ker, mulVecLin_apply, submatrix_map, funext_iff,
    ← RingHom.map_mulVec, Pi.zero_apply, FaithfulSMul.algebraMap_eq_zero_iff] using h

/-- Over a field, a matrix has rank less than its number of columns exactly when some nonzero
vector lies in its kernel. -/
theorem rank_lt_card_iff_exists_mulVec_eq_zero {K m ι : Type*} [Field K] [Fintype ι]
    (A : Matrix m ι K) : A.rank < Fintype.card ι ↔ ∃ v ≠ 0, A *ᵥ v = 0 := by
  rw [← Nat.sub_pos_iff_lt, ← finrank_ker_mulVecLin, Nat.pos_iff_ne_zero, ne_eq,
    Submodule.finrank_eq_zero, ← ne_eq, Submodule.ne_bot_iff]
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  exact ⟨fun ⟨v, hv, h0⟩ => ⟨v, h0, hv⟩, fun ⟨v, h0, hv⟩ => ⟨v, hv, h0⟩⟩

/-- The kernel of a matrix over a field has dimension at most its number of columns. -/
theorem finrank_ker_mulVecLin_le_card {K m ι : Type*} [Field K] [Fintype ι] (A : Matrix m ι K) :
    Module.finrank K (LinearMap.ker A.mulVecLin) ≤ Fintype.card ι :=
  A.finrank_ker_mulVecLin ▸ Nat.sub_le _ _

/-- The kernel of a matrix over a field with independent rows has dimension equal to its
number of columns minus its number of rows. -/
theorem finrank_ker_mulVecLin_of_linearIndependent_rows {K m ι : Type*} [Field K]
    [Fintype m] [Fintype ι] {A : Matrix m ι K} (hA : LinearIndependent K A.row) :
    Module.finrank K (LinearMap.ker A.mulVecLin) = Fintype.card ι - Fintype.card m := by
  rw [finrank_ker_mulVecLin, hA.rank_matrix]

/-- Let `x : m → ι → K` be a linearly independent family of vectors, and `A` a matrix with
linearly independent rows, with `#m + #n = #ι` where `n` indexes the rows of `A`, such that every
`x i` has dot product zero with every row of `A`. Then the kernel of `A` is the span of `x`. -/
theorem ker_mulVecLin_eq_span_of_dotProduct_eq_zero {K ι m n : Type*} [Field K] [Fintype ι]
    [Fintype m] [Fintype n] (hmn : Fintype.card m + Fintype.card n = Fintype.card ι)
    {x : m → ι → K} {A : Matrix n ι K} (hx : LinearIndependent K x)
    (hA : LinearIndependent K A.row) (hxA : ∀ i j, x i ⬝ᵥ A.row j = 0) :
    LinearMap.ker A.mulVecLin = Submodule.span K (Set.range x) := by
  have hle : Submodule.span K (Set.range x) ≤ LinearMap.ker A.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply]
    ext j
    simp [mulVec_apply, dotProduct_comm, hxA]
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [finrank_span_eq_card hx, finrank_ker_mulVecLin_of_linearIndependent_rows hA]
  omega

end KernelDimension

section WeightedGram

/-- A Gram matrix with strictly positive diagonal weights has the same kernel as the original
matrix over a linearly ordered commutative ring. This is the weighted analogue of
`Matrix.ker_mulVecLin_transpose_mul_self`. -/
theorem ker_mulVecLin_transpose_mul_diagonal_mul {R m n : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n R) (w : m → R) (hw : ∀ i, 0 < w i) :
    LinearMap.ker (Aᵀ * diagonal w * A).mulVecLin = LinearMap.ker A.mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec]
  constructor
  · intro h
    have h' := congrArg (dotProduct x) h
    rw [dotProduct_transpose_mulVec, dotProduct_zero] at h'
    have hs : w ⬝ᵥ (fun i ↦ (A *ᵥ x) i ^ 2) = 0 := by
      simpa only [mulVec_diagonal, dotProduct, pow_two, mul_assoc] using h'
    have hz := (TauCeti.dotProduct_eq_zero_iff_of_pos hw (fun i ↦ sq_nonneg ((A *ᵥ x) i))).1 hs
    ext i
    exact sq_eq_zero_iff.1 (congrFun hz i)
  · intro h
    rw [h, mulVec_zero, mulVec_zero]

/-- A Gram matrix with strictly positive diagonal weights has the same rank as the original
matrix over a linearly ordered field. This is the weighted analogue of
`Matrix.rank_transpose_mul_self`. -/
theorem rank_transpose_mul_diagonal_mul {R m n : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype m] [Finite n] [DecidableEq m]
    (A : Matrix m n R) (w : m → R) (hw : ∀ i, 0 < w i) :
    (Aᵀ * diagonal w * A).rank = A.rank := by
  let := Fintype.ofFinite n
  have h := congrArg (fun S : Submodule R (n → R) ↦ Module.finrank R S)
    (ker_mulVecLin_transpose_mul_diagonal_mul A w hw)
  rw [finrank_ker_mulVecLin, finrank_ker_mulVecLin] at h
  have hA := A.rank_le_card_width
  have hGram := (Aᵀ * diagonal w * A).rank_le_card_width
  omega

/-- After mapping a matrix and its positively weighted transpose from a linearly ordered field
to any field, the kernel of the weighted transpose complements the column range of the matrix.
The target field can be unordered. -/
theorem isCompl_ker_mulVecLin_transpose_mul_diagonal_range_map {R K m n : Type*} [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] [Field K] [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n R) (φ : R →+* K) (w : m → R) (hw : ∀ i, 0 < w i) :
    IsCompl (LinearMap.ker ((Aᵀ * diagonal w).map φ).mulVecLin)
      (LinearMap.range (A.map φ).mulVecLin) := by
  set D := A.map φ
  set B := (Aᵀ * diagonal w).map φ
  have hrank : (B * D).rank = D.rank := by
    dsimp only [B, D]
    rw [← Matrix.map_mul, Matrix.rank_map, Matrix.rank_map]
    exact rank_transpose_mul_diagonal_mul A w hw
  have hrankB : B.rank ≤ D.rank := by
    dsimp only [B, D]
    rw [Matrix.rank_map, Matrix.rank_map]
    exact (Matrix.rank_mul_le_left _ _).trans_eq A.rank_transpose
  apply (Submodule.isCompl_iff_disjoint _ _ ?_).2
  · apply Disjoint.symm
    apply Submodule.disjoint_ker_of_finrank_le B.mulVecLin
    rw [← LinearMap.range_comp, ← mulVecLin_mul, finrank_range_mulVecLin,
      finrank_range_mulVecLin, hrank]
  · rw [finrank_ker_mulVecLin, finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card]
    omega

end WeightedGram

section FullColumnRank

variable {R m n : Type*} [CommSemiring R] [OrzechProperty R] [Nontrivial R] [Fintype n]

/-- A matrix has full column rank exactly when matrix-vector multiplication by it is injective.
The row index type need not be finite. -/
theorem rank_eq_card_iff_mulVec_injective (B : Matrix m n R) :
    B.rank = Fintype.card n ↔ Function.Injective B.mulVec := by
  rw [mulVec_injective_iff, ← finrank_span_range_col,
    linearIndependent_iff_card_eq_finrank_span, Set.finrank, eq_comm]

end FullColumnRank

/-- Over an integral domain, a square matrix has full rank exactly when its determinant is
nonzero. -/
theorem rank_eq_card_iff_det_ne_zero {R n : Type*} [CommRing R] [IsDomain R] [Fintype n]
    [DecidableEq n] (A : Matrix n n R) : A.rank = Fintype.card n ↔ A.det ≠ 0 := by
  refine ⟨fun h hdet ↦ ?_, rank_of_det_ne_zero⟩
  obtain ⟨v, hv, hAv⟩ := exists_mulVec_eq_zero_iff.2 hdet
  exact hv ((rank_eq_card_iff_mulVec_injective A).1 h (hAv.trans (mulVec_zero A).symm))

section LeftInverse

/-- A matrix with a left inverse has at least as many rows as columns, over a semiring with the rank
condition, such as a nontrivial commutative ring. -/
theorem card_le_card_of_mul_eq_one {R m n : Type*} [Semiring R] [RankCondition R] [Fintype m]
    [Fintype n] [DecidableEq n] {B : Matrix n m R} {A : Matrix m n R} (h : B * A = 1) :
    Fintype.card n ≤ Fintype.card m :=
  -- every row vector `w` is `(w ᵥ* B) ᵥ* A`
  card_le_of_surjective R (vecMulLinear A) fun w ↦ ⟨w ᵥ* B, by simp [vecMul_vecMul, h]⟩

end LeftInverse

section FiniteRows

/-- Over a semiring with the rank condition, if `A.mulVec` is surjective, then `A` has
finitely many rows. -/
theorem finite_of_mulVec_surjective {K : Type*} [Semiring K] [RankCondition K]
    {m n : Type*} [Fintype n]
    (A : Matrix m n K) (h : Function.Surjective A.mulVec) : Finite m := by
  classical
  by_contra hn
  let : Infinite m := not_finite_iff_infinite.mp hn
  let f : Fin (Fintype.card n + 1) ↪ m := Fin.valEmbedding.trans (Infinite.natEmbedding m)
  have hs : Function.Surjective (A.submatrix f (Equiv.refl n)).mulVec := by
    intro b
    obtain ⟨v, hv⟩ := h (Function.extend f b 0)
    refine ⟨v, ?_⟩
    rw [submatrix_mulVec_equiv, Equiv.refl_symm, Equiv.coe_refl, Function.comp_id, hv,
      Function.extend_comp f.injective]
  obtain ⟨C, hC⟩ := mulVec_surjective_iff_exists_right_inverse.mp hs
  simpa using card_le_card_of_mul_eq_one hC

/-- Over a field, `A.mulVec` is surjective exactly when the rows of `A` are linearly
independent. -/
theorem mulVec_surjective_iff_linearIndependent_row {K : Type*} [Field K] {m n : Type*}
    [Finite m] [Fintype n] {A : Matrix m n K} :
    A.mulVec.Surjective ↔ LinearIndependent K A.row := by
  have := Fintype.ofFinite m
  refine ⟨fun h ↦ ?_, fun h ↦ h.mulVec_surjective⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, finrank_span_range_row]
  exact (mulVec_surjective_iff_rank_eq_card.mp h).symm

end FiniteRows

section ExactRankFactorization

variable {R m n : Type*} [CommSemiring R] [StrongRankCondition R] [Finite n]

/-- If `M = L * C` has rank equal to the number of columns of `L`, then `L`
has full column rank. This holds over a commutative semiring with the strong rank condition;
the row index type need not be finite. -/
theorem rank_left_factor_eq {ι : Type*} [Fintype ι]
    {M : Matrix m n R} {L : Matrix m ι R}
    {C : Matrix ι n R} (hM : M.rank = Fintype.card ι)
    (h : M = L * C) : L.rank = Fintype.card ι := by
  refine le_antisymm (by simpa using L.rank_le_card_width) ?_
  calc Fintype.card ι = M.rank := hM.symm
    _ = (L * C).rank := by rw [h]
    _ ≤ L.rank := rank_mul_le_left L C

/-- If `M = L * C` has rank equal to the number of rows of `C`, then `C`
has full row rank. This holds over a commutative semiring with the strong rank condition;
the row index type of `M` need not be finite. -/
theorem rank_right_factor_eq {ι : Type*} [Fintype ι]
    {M : Matrix m n R} {L : Matrix m ι R}
    {C : Matrix ι n R} (hM : M.rank = Fintype.card ι)
    (h : M = L * C) : C.rank = Fintype.card ι := by
  refine le_antisymm C.rank_le_card_height ?_
  calc Fintype.card ι = M.rank := hM.symm
    _ = (L * C).rank := by rw [h]
    _ ≤ C.rank := rank_mul_le_right L C

end ExactRankFactorization

/-- If `D` is an inner inverse of `A` (`A D A = A`), then `A D` has the rank of `A`. -/
theorem rank_mul_eq_left_of_mul_mul_eq_self {R m n : Type*} [CommSemiring R]
    [StrongRankCondition R] [Fintype m] [Fintype n] {A : Matrix m n R} {D : Matrix n m R}
    (h : A * D * A = A) : (A * D).rank = A.rank := by
  refine (rank_mul_le_left _ _).antisymm ?_
  conv_lhs => rw [← h]
  exact rank_mul_le_left _ _

/-- Over a commutative semiring with the strong rank condition, the cardinal rank of a finite sum of
outer products `vecMulVec (u i) (v i)` is at most the number of terms, with no finiteness assumption
on the row or column index types. -/
theorem cRank_sum_vecMulVec_le {R m n ι : Type*} [CommSemiring R] [StrongRankCondition R]
    (s : Finset ι) (u : ι → m → R) (v : ι → n → R) :
    (∑ i ∈ s, vecMulVec (u i) (v i)).cRank ≤ s.card := by
  classical
  have hle : Submodule.span R (Set.range (∑ i ∈ s, vecMulVec (u i) (v i)).col) ≤
      Submodule.span R (s.image u : Set (m → R)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    simp only [col_sum, Finset.sum_apply, col_vecMulVec, op_smul_eq_smul]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ <| Submodule.subset_span <| Finset.mem_coe.mpr <|
        Finset.mem_image_of_mem u hi
  rw [cRank]
  exact (Submodule.rank_mono hle).trans <| (rank_span_finset_le (s.image u)).trans <|
    Nat.cast_le.mpr Finset.card_image_le

/-- Over a semiring with the strong rank condition and right cancellation of nonzero elements, a
square matrix with nonzero diagonal entries and zero off-diagonal entries has cardinal rank equal to
the lifted cardinality of its index type. -/
theorem cRank_eq_lift_mk_of_diag_ne_zero_of_offDiag_eq_zero.{u, v} {R : Type u} {m : Type v}
    [Semiring R] [StrongRankCondition R] [IsRightCancelMulZero R]
    (A : Matrix m m R) (hdiag : ∀ i, A i i ≠ 0) (hoff : ∀ i j, i ≠ j → A i j = 0) :
    A.cRank = Cardinal.lift.{u} (Cardinal.mk m) := by
  have hli : LinearIndependent R A.col := by
    intro c₁ c₂ h
    ext a
    have ha := congr_fun h a
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, col_apply] at ha
    have hzero (c : m →₀ R) : ∑ b ∈ c.support, c b * A a b = c a * A a a :=
      Finset.sum_eq_single a
        (fun b _ hba ↦ by rw [hoff a b hba.symm, mul_zero])
        (fun ha_mem ↦ by rw [Finsupp.notMem_support_iff.mp ha_mem, zero_mul])
    rw [hzero c₁, hzero c₂] at ha
    exact mul_right_cancel₀ (hdiag a) ha
  rw [cRank, rank_span hli, ← Cardinal.lift_umax,
    ← Cardinal.mk_range_eq_of_injective hli.injective, Cardinal.lift_id']

/-- Left multiplication by a full-column-rank matrix preserves matrix rank. -/
theorem rank_mul_eq_right_of_rank_eq_card {R m r o : Type*} [CommRing R] [IsDomain R]
    [Fintype r] [Finite o] (A : Matrix m r R) (B : Matrix r o R)
    (hA : A.rank = Fintype.card r) : (A * B).rank = B.rank := by
  apply le_antisymm (rank_mul_le_right A B)
  have h := rank_mul_ge A B
  omega

/-- Right multiplication by a full-row-rank matrix preserves matrix rank. -/
theorem rank_mul_eq_left_of_rank_eq_card {R m r o : Type*} [CommRing R] [IsDomain R]
    [Fintype r] [Finite o] (A : Matrix m r R) (B : Matrix r o R)
    (hB : B.rank = Fintype.card r) : (A * B).rank = A.rank := by
  apply le_antisymm (rank_mul_le_left A B)
  have h := rank_mul_ge A B
  omega

section ExactRankFactorRange

variable {𝕜 m n : Type*} [Field 𝕜] [Fintype n]

/-- An exact-rank left factor spans the column space of the factored matrix. -/
theorem range_left_factor_eq {ι : Type*} [Fintype ι]
    {M : Matrix m n 𝕜} {L : Matrix m ι 𝕜}
    {R : Matrix ι n 𝕜} (hM : M.rank = Fintype.card ι) (h : M = L * R) :
    LinearMap.range L.mulVecLin = LinearMap.range M.mulVecLin := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rw [h, mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · have hL := rank_left_factor_eq hM h
    rw [← finrank_range_mulVecLin] at hM hL
    exact hM.trans hL.symm

end ExactRankFactorRange

section ToMatrix

/-- Over a field, the map represented by `A` in finite bases `v` and `w` is surjective
exactly when the rows of `A` are linearly independent. -/
theorem toLin_surjective_iff_linearIndependent_row {K V W m n : Type*}
    [Field K] [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]
    [Fintype n] [DecidableEq n] [Finite m] (A : Matrix m n K)
    (v : Module.Basis n K V) (w : Module.Basis m K W) :
    Function.Surjective (toLin v w A) ↔ LinearIndependent K A.row := by
  let := Fintype.ofFinite m
  have hcoords : w.equivFun ∘ toLin v w A = A.mulVec ∘ v.equivFun := by
    funext x
    simpa only [Function.comp_apply, Module.Basis.equivFun_apply] using repr_toLin v w A x
  rw [← mulVec_surjective_iff_linearIndependent_row,
    ← Function.Surjective.of_comp_iff _ v.equivFun.surjective, ← hcoords,
    Function.Surjective.of_comp_iff' w.equivFun.bijective]

/-- Over a semiring, with finitely many columns, matrices of rank `r` and standard-coordinate
linear maps of rank `r` have the same cardinality via right multiplication by the transpose. -/
theorem _root_.TauCeti.natCard_matrix_rank_eq_natCard_linearMap_finrank_range
    (K m n : Type*) [Semiring K] [Finite n] (r : ℕ) :
    Nat.card {A : Matrix m n K // A.rank = r} =
      Nat.card {f : (n → K) →ₗ[K] (m → K) // Module.finrank K f.range = r} := by
  classical
  let := Fintype.ofFinite n
  let e := (transposeLinearEquiv m n K K).toEquiv.trans
    (toLinearMapRight' (R := K) (m := n) (n := m)).toEquiv
  refine Nat.card_congr (e.subtypeEquiv (fun A ↦ ?_))
  have hmap : e A = Aᵀ.vecMulLinear := by
    exact LinearMap.ext fun x ↦ by
      simp only [e, Equiv.trans_apply, LinearEquiv.coe_toEquiv, transposeLinearEquiv_apply,
        AddEquiv.toFun_eq_coe, transposeAddEquiv_apply, toLinearMapRight'_apply, vecMulLinear_apply]
  rw [hmap, range_vecMulLinear, row_transpose, finrank_span_range_col]

/-- The rank of the matrix of a linear map in any pair of bases is the dimension of its range. -/
theorem _root_.LinearMap.rank_toMatrix {R M₁ M₂ : Type*} [CommSemiring R] [AddCommMonoid M₁]
    [Module R M₁] [AddCommMonoid M₂] [Module R M₂] {m n : Type*} [Fintype m] [DecidableEq m]
    [Finite n] (f : M₁ →ₗ[R] M₂) (v₁ : Module.Basis m R M₁) (v₂ : Module.Basis n R M₂) :
    (LinearMap.toMatrix v₁ v₂ f).rank = Module.finrank R (LinearMap.range f) := by
  rw [rank_eq_finrank_range_toLin _ v₂ v₁, toLin_toMatrix]

/-- If the matrix of `g` in bases `e'`, `e` is the transpose of the matrix of `f` in bases `c`,
`c'`, then the ranges of `f` and `g` have the same dimension. -/
theorem _root_.LinearMap.finrank_range_eq_of_toMatrix_eq_transpose {K V V' W W' : Type*}
    [Field K] [AddCommMonoid V] [Module K V] [AddCommMonoid V'] [Module K V'] [AddCommMonoid W]
    [Module K W] [AddCommMonoid W'] [Module K W'] {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {c : Module.Basis ι K V} {c' : Module.Basis ι' K V'}
    {e : Module.Basis ι K W} {e' : Module.Basis ι' K W'} {f : V →ₗ[K] V'} {g : W' →ₗ[K] W}
    (h : LinearMap.toMatrix e' e g = (LinearMap.toMatrix c c' f)ᵀ) :
    Module.finrank K (LinearMap.range g) = Module.finrank K (LinearMap.range f) := by
  rw [← g.rank_toMatrix e' e, h, rank_transpose, f.rank_toMatrix]

end ToMatrix

section Conjugation

/-- Conjugation by an invertible matrix preserves the rank. -/
@[simp]
theorem rank_conjAct_smul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (g : ConjAct (GL n R)) (A : Matrix n n R) : (g • A).rank = A.rank := by
  rw [ConjAct.units_smul_def, rank_mul_eq_left_of_isUnit_det _ _ (isUnits_det_units _),
    rank_mul_eq_right_of_isUnit_det _ _ (isUnits_det_units _)]

/-- Negation preserves the rank. -/
@[simp]
theorem rank_neg {m n R : Type*} [Finite n] [CommRing R] (A : Matrix m n R) :
    (-A).rank = A.rank := by
  simpa using rank_smul_of_mem_nonZeroDivisors A (isUnit_one (M := R)).neg.mem_nonZeroDivisors

/-- If `N i j = d i * M i j * e j` with units `d i` and `e j` of a commutative semiring, then `N`
and `M` have the same rank. The index types need not be finite. -/
theorem rank_eq_of_apply_eq_mul_mul {m n R : Type*} [CommSemiring R] {M N : Matrix m n R}
    {d : m → R} {e : n → R} (hd : ∀ i, IsUnit (d i)) (he : ∀ j, IsUnit (e j))
    (h : ∀ i j, N i j = d i * M i j * e j) : N.rank = M.rank := by
  let D : (m → R) ≃ₗ[R] (m → R) :=
    LinearEquiv.piCongrRight fun i ↦ DistribMulAction.toLinearEquiv R R (hd i).unit
  have hcol (j : n) : N.col j = (he j).unit • D (M.col j) := by
    ext i
    simp [D, h, Units.smul_def, mul_comm]
  have hspan : Submodule.span R (Set.range N.col) =
      (Submodule.span R (Set.range M.col)).map D.toLinearMap := by
    rw [Submodule.map_span, ← Set.range_comp, funext hcol]
    simpa only [Set.image_univ, LinearEquiv.coe_toLinearMap, Function.comp_def] using
      Submodule.span_image_units_smul (D ∘ M.col) (fun j ↦ (he j).unit) Set.univ
  rw [← finrank_span_range_col, hspan, LinearEquiv.finrank_map_eq, finrank_span_range_col]

/-- Inverting two invertible matrices preserves the rank of their difference. -/
theorem rank_inv_sub_inv {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {P Q : Matrix n n R} (hP : IsUnit P) (hQ : IsUnit Q) :
    (P⁻¹ - Q⁻¹).rank = (P - Q).rank := by
  have hdetP := (isUnit_iff_isUnit_det _).mp hP
  have hdetQ := (isUnit_iff_isUnit_det _).mp hQ
  rw [inv_sub_inv (iff_of_true hP hQ),
    rank_mul_eq_left_of_isUnit_det _ _ (isUnit_nonsing_inv_det _ hdetQ),
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_nonsing_inv_det _ hdetP),
    ← neg_sub P Q, rank_neg]

/-- For an invertible `h`, the displacement `A h⁻¹ - 1` has the same rank as the difference
`A - h`, which is the displacement multiplied on the right by `h`. -/
theorem rank_mul_inv_sub_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (h : GL n R) : (A * (h⁻¹ : GL n R) - 1).rank = (A - h).rank := by
  rw [← rank_mul_eq_left_of_isUnit_det (h : Matrix n n R) _ (isUnits_det_units h), Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.mul_one]

/-- For an invertible `X`, the displacements `X Y - 1` and `Y X - 1` have the same rank: they are
conjugate by `X`. -/
theorem rank_mul_sub_one_comm {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (X : GL n R) (Y : Matrix n n R) : ((X : Matrix n n R) * Y - 1).rank = (Y * X - 1).rank := by
  rw [← rank_conjAct_smul (ConjAct.toConjAct X⁻¹), ConjAct.units_smul_def,
    ConjAct.ofConjAct_toConjAct]
  simp [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc]

/-- For an invertible `h`, the range of the linear map `A - h` has dimension the rank of the
displacement `A h⁻¹ - 1`. -/
theorem finrank_range_mulVecLin_sub_mulVecLin {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (A : Matrix n n R) (h : GL n R) :
    Module.finrank R (A.mulVecLin - (h : Matrix n n R).mulVecLin).range =
      (A * (h⁻¹ : GL n R) - 1).rank := by
  rw [rank_mul_inv_sub_one, ← toLin'_apply', ← toLin'_apply', ← map_sub, toLin'_apply',
    finrank_range_mulVecLin]

end Conjugation

/-- Over a domain with the strong rank condition, such as a commutative domain or a field, a matrix
with finitely many columns has rank zero exactly when it is zero. -/
@[simp]
theorem rank_eq_zero_iff {R m n : Type*} [Ring R] [IsDomain R] [StrongRankCondition R] [Finite n]
    {A : Matrix m n R} : A.rank = 0 ↔ A = 0 :=
  rank_eq_zero_iff_of_eRank_ne_top (eRank_ne_top_of_finite_width A)

variable {K : Type*} [Field K] {m n : Type*} [Finite n]

section

variable [Fintype m]

/-- A matrix has full row rank exactly when right multiplication by it is injective. -/
theorem rank_eq_card_iff_vecMul_injective (B : Matrix m n K) :
    B.rank = Fintype.card m ↔ Function.Injective B.vecMul := by
  rw [vecMul_injective_iff, ← finrank_span_range_row,
    linearIndependent_iff_card_eq_finrank_span, Set.finrank, eq_comm]

end

/-- The rank of a sum of matrices over a field is at most the sum of the ranks. -/
theorem rank_add_le (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  have := Fintype.ofFinite n
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin,
    mulVecLin_add]
  refine (Submodule.finrank_mono ?_).trans
    (Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range A.mulVecLin)
      (LinearMap.range B.mulVecLin))
  exact LinearMap.range_add_le A.mulVecLin B.mulVecLin

/-- Over a field, if `P + e + Q = 1` then the ranks of `P`, `e` and `Q` add up to at least the
size of the matrices. -/
lemma card_le_rank_add_rank_add_rank [Fintype m] [DecidableEq m] (P e Q : Matrix m m K)
    (h : P + e + Q = 1) : Fintype.card m ≤ P.rank + e.rank + Q.rank := by
  rw [← rank_one (R := K) (n := m), ← h]
  exact (rank_add_le _ _).trans (Nat.add_le_add_right (rank_add_le _ _) _)

/-- Over a field, let `e` be an idempotent and `A₁`, `A₂` matrices with `e A₁ = 0`, `A₂ e = 0` and
`A₂ A₁ = 0`. Then the ranks of `e`, `A₁` and `A₂` add up to at most the size of `e`: the images of
`e` and `A₁` are independent and both lie in the kernel of `A₂`. -/
lemma rank_add_rank_add_rank_le [Fintype m] {a c : Type*} [Finite a] (e : Matrix m m K)
    (A₁ : Matrix m a K) (A₂ : Matrix c m K) (he : e * e = e) (h₁ : e * A₁ = 0) (h₂ : A₂ * e = 0)
    (h₃ : A₂ * A₁ = 0) : e.rank + A₁.rank + A₂.rank ≤ Fintype.card m := by
  classical
  have := Fintype.ofFinite a
  have hdisj : LinearMap.range e.mulVecLin ⊓ LinearMap.range A₁.mulVecLin = ⊥ := by
    refine eq_bot_iff.2 fun x ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ ↦ ?_
    simp only [mulVecLin_apply] at hy hz
    have h1 : e *ᵥ x = x := by rw [← hy, mulVec_mulVec, he]
    have h2 : e *ᵥ x = 0 := by rw [← hz, mulVec_mulVec, h₁, zero_mulVec]
    exact (Submodule.mem_bot K).2 (h1.symm.trans h2)
  have hle : LinearMap.range e.mulVecLin ⊔ LinearMap.range A₁.mulVecLin ≤
      LinearMap.ker A₂.mulVecLin := by
    refine sup_le ?_ ?_ <;> rintro _ ⟨y, rfl⟩ <;>
      simp [LinearMap.mem_ker, mulVec_mulVec, h₂, h₃]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range e.mulVecLin)
    (LinearMap.range A₁.mulVecLin)
  rw [hdisj, finrank_bot, add_zero] at hsum
  have hker := LinearMap.finrank_range_add_finrank_ker A₂.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hker
  have := Submodule.finrank_mono hle
  simp only [← finrank_range_mulVecLin]
  omega

/-- A decomposition of the identity into a homology projector and two null-homotopy terms
computes the sum of the three ranks. -/
lemma rank_add_rank_add_rank_eq_card [Fintype m] [DecidableEq m]
    {a c : Type*} [Fintype a] [Fintype c] (e : Matrix m m K)
    (A₁ : Matrix m a K) (A₂ : Matrix c m K) (σ : Matrix a m K) (τ : Matrix m c K)
    (he : e * e = e) (h₁ : e * A₁ = 0) (h₂ : A₂ * e = 0) (h₃ : A₂ * A₁ = 0)
    (h : e + A₁ * σ + τ * A₂ = 1) : e.rank + A₁.rank + A₂.rank = Fintype.card m := by
  have hle := rank_add_rank_add_rank_le e A₁ A₂ he h₁ h₂ h₃
  have hge := card_le_rank_add_rank_add_rank _ _ _ h
  have hσ := rank_mul_le_left A₁ σ
  have hτ := rank_mul_le_right τ A₂
  omega

/-- The ranks of an idempotent matrix `e` and of the complementary idempotent `1 - e` add up to
the size of the matrix: this is the decomposition `e + (1 - e) = 1` with `e (1 - e) = 0`. -/
theorem IsIdempotentElem.rank_one_sub_add_rank [Fintype m] [DecidableEq m] {e : Matrix m m K}
    (he : IsIdempotentElem e) : (1 - e).rank + e.rank = Fintype.card m := by
  have h := rank_add_rank_add_rank_eq_card e (1 - e) (0 : Matrix m m K) 1 0 he.eq
    (by rw [mul_sub, mul_one, he.eq, sub_self]) (zero_mul _) (zero_mul _) (by simp)
  rw [rank_zero, add_zero] at h
  omega

/-- The rank of the sum of two idempotent matrices `p` and `q` with `p * q = 0` and `q * p = 0`
is the sum of their ranks: `p`, `q` and `1 - p - q` are mutually annihilating, and `p + q` is the
idempotent complementary to `1 - p - q`. -/
theorem IsIdempotentElem.rank_add [Fintype m] {p q : Matrix m m K}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hpq : p * q = 0) (hqp : q * p = 0) :
    (p + q).rank = p.rank + q.rank := by
  classical
  have hle := rank_add_rank_add_rank_le p q (1 - p - q) hp.eq hpq
    (by simp [sub_mul, hp.eq, hqp]) (by simp [sub_mul, hq.eq, hpq])
  have hcard := IsIdempotentElem.rank_one_sub_add_rank (hp.add hq (by simp [hpq, hqp]))
  rw [← sub_sub] at hcard
  have := rank_add_le p q
  omega

/-- The rank of a sum of orthogonal idempotent matrices is the sum of their ranks: the range of
the sum is the direct sum of the ranges. -/
theorem OrthogonalIdempotents.rank_sum [Fintype m] [DecidableEq m] {I : Type*}
    {e : I → Matrix m m K} (he : OrthogonalIdempotents e) (s : Finset I) :
    (∑ i ∈ s, e i).rank = ∑ i ∈ s, (e i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hqp : (∑ i ∈ s, e i) * e a = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i hi => he.ortho (ne_of_mem_of_not_mem hi ha)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact IsIdempotentElem.rank_add (he.idem a) he.isIdempotentElem_sum
      (he.mul_sum_of_notMem ha) hqp

/-- There are at most `n` nonzero orthogonal idempotents in the `n × n` matrices over a field. -/
theorem OrthogonalIdempotents.card_le_card [Fintype m] [DecidableEq m] {I : Type*} [Fintype I]
    {e : I → Matrix m m K} (he : OrthogonalIdempotents e) (h0 : ∀ i, e i ≠ 0) :
    Fintype.card I ≤ Fintype.card m :=
  calc Fintype.card I = ∑ _i : I, 1 := by simp
    _ ≤ ∑ i, (e i).rank :=
      Finset.sum_le_sum fun i _ ↦ Nat.one_le_iff_ne_zero.2 fun h ↦ h0 i (rank_eq_zero_iff.1 h)
    _ = (∑ i, e i).rank := (OrthogonalIdempotents.rank_sum he _).symm
    _ ≤ _ := rank_le_card_width _

/-- The rank of a linear combination of orthogonal idempotent matrices over a field is the sum of
the ranks of those with nonzero coefficient. -/
theorem OrthogonalIdempotents.rank_sum_smul [DecidableEq K] [Fintype m] [DecidableEq m] {I : Type*}
    {e : I → Matrix m m K} (he : OrthogonalIdempotents e) (s : Finset I) (c : I → K) :
    (∑ i ∈ s, c i • e i).rank = ∑ i ∈ s with c i ≠ 0, (e i).rank := by
  -- The combination with the inverse coefficients is an inner inverse of `∑ i ∈ s, c i • e i`, and
  -- the product of the two is the sum of the `e i` with `c i ≠ 0`.
  have hrank := rank_mul_eq_left_of_mul_mul_eq_self
    (A := ∑ i ∈ s, c i • e i) (D := ∑ i ∈ s, (c i)⁻¹ • e i) (by simp [he.sum_smul_mul_sum_smul])
  have hsum : ∑ i ∈ s, (c i * (c i)⁻¹) • e i = ∑ i ∈ s with c i ≠ 0, e i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : c i = 0 <;> simp [hi]
  rw [← hrank, he.sum_smul_mul_sum_smul, hsum, OrthogonalIdempotents.rank_sum he]

section Field

variable {K : Type*} [Field K] {ι₀ ι₁ ι₂ : Type*} [Fintype ι₀] [Fintype ι₁] [Fintype ι₂]

/-- **Ranks in a split complex over a field.** Let `B * A = 0` over a field, and suppose that the
middle term `K^{ι₁}` is split by matrices `I`, `P` with `P I = 1`, `B I = 0`, `P A = 0` and
`I P + A σ + τ B = 1`. Then `rank A + rank B + |k| = |ι₁|`: the cohomology has dimension `|k|`. -/
theorem rank_add_rank_add_card_eq {k : Type*} [Fintype k] [DecidableEq k] [DecidableEq ι₁]
    (A : Matrix ι₁ ι₀ K) (B : Matrix ι₂ ι₁ K) (I : Matrix ι₁ k K) (P : Matrix k ι₁ K)
    (σ : Matrix ι₀ ι₁ K) (τ : Matrix ι₁ ι₂ K) (hBA : B * A = 0) (hPI : P * I = 1)
    (hBI : B * I = 0) (hPA : P * A = 0) (h : I * P + A * σ + τ * B = 1) :
    A.rank + B.rank + Fintype.card k = Fintype.card ι₁ := by
  have hk : (I * P).rank = Fintype.card k := by
    refine le_antisymm ((rank_mul_le_right _ _).trans (rank_le_card_height P)) ?_
    calc Fintype.card k = (1 : Matrix k k K).rank := (rank_one).symm
      _ = (P * (I * P) * I).rank := by
        rw [← Matrix.mul_assoc, hPI, Matrix.one_mul, hPI]
      _ ≤ (I * P).rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  have hrank := rank_add_rank_add_rank_eq_card (I * P) A B σ τ
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hPI, Matrix.one_mul])
    (by rw [Matrix.mul_assoc, hPA, Matrix.mul_zero])
    (by rw [← Matrix.mul_assoc, hBI, Matrix.zero_mul]) hBA h
  omega

end Field

omit [Finite n] in
/-- The column space of a matrix over a field `K` has `|K| ^ rank` elements. Over an infinite
field both sides are `0` unless the rank is `0`. -/
theorem natCard_range_mulVec_eq_pow_rank [Fintype n] (A : Matrix m n K) :
    Nat.card (Set.range A.mulVec) = Nat.card K ^ A.rank := by
  rw [← finrank_range_mulVecLin, ← Module.natCard_eq_pow_finrank, ← coe_mulVecLin,
    ← LinearMap.coe_range, SetLike.coe_sort_coe]

/-- Every matrix with finitely many columns over a field factors through a space whose dimension
is its rank. The factorization also applies to a rank-zero matrix, with inner index type `Fin 0`. -/
theorem exists_eq_mul_fin_rank (A : Matrix m n K) :
    ∃ (L : Matrix m (Fin A.rank) K) (R : Matrix (Fin A.rank) n K), A = L * R := by
  classical
  have := Fintype.ofFinite n
  let e : LinearMap.range A.mulVecLin ≃ₗ[K] (Fin A.rank → K) :=
    ((Module.finBasis K (LinearMap.range A.mulVecLin)).reindex
      (finCongr A.finrank_range_mulVecLin)).equivFun
  let l := (LinearMap.range A.mulVecLin).subtype.comp e.symm.toLinearMap
  let r := e.toLinearMap.comp A.mulVecLin.rangeRestrict
  have h : l.comp r = A.mulVecLin := by
    ext v i
    simp [l, r, LinearMap.comp_apply]
  refine ⟨LinearMap.toMatrix' l, LinearMap.toMatrix' r, ?_⟩
  rw [← LinearMap.toMatrix'_comp, h, Matrix.toMatrix'_mulVecLin]

/-- A rank bound gives a factorization through `Fin r`, padding an exact-rank factorization
with zero columns and rows when necessary. -/
theorem exists_eq_mul_of_rank_le (A : Matrix m n K) {r : ℕ} (h : A.rank ≤ r) :
    ∃ (L : Matrix m (Fin r) K) (R : Matrix (Fin r) n K), A = L * R := by
  classical
  obtain ⟨L, R, hA⟩ := A.exists_eq_mul_fin_rank
  let e : Fin r ≃ Fin A.rank ⊕ Fin (r - A.rank) :=
    (finCongr (Nat.add_sub_of_le h).symm).trans finSumFinEquiv.symm
  refine ⟨(fromCols L (0 : Matrix m (Fin (r - A.rank)) K)).submatrix id e,
    (fromRows R (0 : Matrix (Fin (r - A.rank)) n K)).submatrix e id, ?_⟩
  simpa only [submatrix_mul_equiv, fromCols_mul_fromRows, Matrix.zero_mul, add_zero,
    submatrix_id_id] using hA

/-- Matrix rank is at most `r` if and only if the matrix is a product with inner index `Fin r`.
In particular, rank is the least possible inner dimension of a factorization. -/
theorem rank_le_iff_exists_eq_mul (A : Matrix m n K) (r : ℕ) :
    A.rank ≤ r ↔ ∃ (L : Matrix m (Fin r) K) (R : Matrix (Fin r) n K), A = L * R := by
  refine ⟨A.exists_eq_mul_of_rank_le, ?_⟩
  rintro ⟨L, R, rfl⟩
  exact (rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)

/-- A matrix `A'` over a field has rank at most that of `A` if and only if `A'` factors through
`A` on both sides: `U' * A * U = A'` for some matrices `U'` and `U`.

Adapted from `New.exists_mul_mul_eq_of_rank_le` in
`src/Lib/GaloisRep/Pseudocharacter/SemisimpleRepresentations.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem rank_le_iff_exists_mul_mul_eq {M N : Type*} [Fintype M] [Fintype N]
    {A : Matrix M N K} {A' : Matrix m n K} :
    A'.rank ≤ A.rank ↔ ∃ (U' : Matrix m M K) (U : Matrix N n K), U' * A * U = A' := by
  classical
  have : Fintype n := Fintype.ofFinite n
  refine ⟨fun h ↦ ?_, fun ⟨U', U, h⟩ ↦
    h ▸ (rank_mul_le_left (U' * A) U).trans (rank_mul_le_right U' A)⟩
  let R : Submodule K (M → K) := LinearMap.range A.mulVecLin
  let R' : Submodule K (m → K) := LinearMap.range A'.mulVecLin
  obtain ⟨J, hJ⟩ : ∃ J : R' →ₗ[K] R, Function.Injective J :=
    finrank_le_iff_exists_linearMap.mp (by simpa only [R, R', finrank_range_mulVecLin] using h)
  obtain ⟨lift, hlift⟩ : ∃ lift : R' →ₗ[K] N → K, A.mulVecLin.rangeRestrict ∘ₗ lift = J :=
    Module.projective_lifting_property _ J A.mulVecLin.surjective_rangeRestrict
  obtain ⟨L, hL⟩ : ∃ L : (M → K) →ₗ[K] R', L ∘ₗ R.subtype ∘ₗ J = .id :=
    (R.subtype ∘ₗ J).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (R.injective_subtype.comp hJ))
  have hleft (y : R') : L (A *ᵥ lift y) = y := by
    have hJ_eq : A *ᵥ lift y = (J y : M → K) := congrArg Subtype.val (LinearMap.congr_fun hlift y)
    rw [hJ_eq]
    exact LinearMap.congr_fun hL y
  refine ⟨(R'.subtype ∘ₗ L).toMatrix', (lift ∘ₗ A'.mulVecLin.rangeRestrict).toMatrix',
    ext_iff_mulVec.mpr fun x ↦ ?_⟩
  simp [← mulVec_mulVec, hleft]

section StarOrderedField

variable {R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  {m n : Type*} [Fintype m] [Fintype n]

/-- **The kernel of a matrix and the range of its conjugate transpose are complementary** over a
star-ordered field, such as `ℚ`, `ℝ` or `ℂ` (with `ComplexOrder`). Some such hypothesis is
needed: over `ZMod 2`, the kernel of the `1 × 2` matrix `!![1, 1]` and the range of its transpose
are both the line spanned by `![1, 1]`. -/
theorem isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose (A : Matrix m n R) :
    IsCompl (LinearMap.ker A.mulVecLin) (LinearMap.range Aᴴ.mulVecLin) := by
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).mpr ?_
  · have h := A.mulVecLin.finrank_range_add_finrank_ker
    have hrank : Aᴴ.rank = A.rank := A.rank_conjTranspose
    rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin] at hrank
    rw [hrank, ← h, add_comm]
  · refine Submodule.disjoint_def.mpr fun x hx hx' => ?_
    obtain ⟨y, rfl⟩ := hx'
    have hy : y ∈ LinearMap.ker (Aᴴᴴ * Aᴴ).mulVecLin := by
      simpa [conjTranspose_conjTranspose, mulVec_mulVec] using hx
    rw [ker_mulVecLin_conjTranspose_mul_self] at hy
    exact hy

/-- **The common kernel of a finite family of matrices and the sum of the ranges of their conjugate
transposes are complementary** over a star-ordered field. This is
`Matrix.isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose` for the matrix stacking the family. -/
theorem isCompl_iInf_ker_mulVecLin_iSup_range_mulVecLin_conjTranspose {ι : Type*} [Finite ι]
    (A : ι → Matrix m n R) :
    IsCompl (⨅ i, LinearMap.ker (A i).mulVecLin) (⨆ i, LinearMap.range (A i)ᴴ.mulVecLin) := by
  classical
  have := Fintype.ofFinite ι
  -- Stack the family into one matrix with rows indexed by `ι × m`.
  let B : Matrix (ι × m) n R := of fun p => A p.1 p.2
  have hker : LinearMap.ker B.mulVecLin = ⨅ i, LinearMap.ker (A i).mulVecLin := by
    ext x
    simp [B, Submodule.mem_iInf, funext_iff, mulVec, Prod.forall]
  -- The conjugate transpose of the stack sums the conjugate transposes of its blocks.
  have hsum (y : ι × m → R) : Bᴴ *ᵥ y = ∑ i, (A i)ᴴ *ᵥ fun r => y (i, r) := by
    ext u
    simp [B, mulVec, dotProduct, Fintype.sum_prod_type]
  have hrange : LinearMap.range Bᴴ.mulVecLin = ⨆ i, LinearMap.range (A i)ᴴ.mulVecLin := by
    refine le_antisymm ?_ (iSup_le fun i => ?_)
    · rintro _ ⟨y, rfl⟩
      rw [mulVecLin_apply, hsum]
      exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨_, rfl⟩
    · rintro _ ⟨z, rfl⟩
      refine ⟨fun p => if p.1 = i then z p.2 else 0, ?_⟩
      rw [mulVecLin_apply, hsum, Finset.sum_eq_single i
        (fun j _ hj => by simp only [hj, ite_false]; exact mulVec_zero _) (by simp)]
      simp
  rw [← hker, ← hrange]
  exact B.isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose

/-- The Gram matrix `Fᴴ * F` is invertible exactly when `F` has full column rank. -/
theorem isUnit_conjTranspose_mul_self_iff_rank_eq_card [DecidableEq n] (F : Matrix m n R) :
    IsUnit (Fᴴ * F) ↔ F.rank = Fintype.card n := by
  rw [← mulVec_injective_iff_isUnit, ← rank_eq_card_iff_mulVec_injective,
    rank_conjTranspose_mul_self]

/-- The Gram matrix `G * Gᴴ` is invertible exactly when `G` has full row rank. -/
theorem isUnit_mul_conjTranspose_self_iff_rank_eq_card [DecidableEq m] (G : Matrix m n R) :
    IsUnit (G * Gᴴ) ↔ G.rank = Fintype.card m := by
  rw [← mulVec_injective_iff_isUnit, ← rank_eq_card_iff_mulVec_injective,
    rank_self_mul_conjTranspose]

end StarOrderedField

section StarOrderedFieldFamilies

variable {R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  {m n : Type*} [Finite m] [Fintype n]

/-- The span of a finite family `v` of vectors and the common kernel of the functionals
`x ↦ v i ⬝ᵥ x` are complementary over a star-ordered field with trivial star, such as `ℝ`. -/
theorem _root_.TauCeti.isCompl_span_range_iInf_ker_dotProductBilin [TrivialStar R]
    (v : m → n → R) :
    IsCompl (Submodule.span R (Set.range v))
      (⨅ i, LinearMap.ker (dotProductBilin R R (v i))) := by
  classical
  have := Fintype.ofFinite m
  have hker : LinearMap.ker (of v).mulVecLin =
      ⨅ i, LinearMap.ker (dotProductBilin R R (v i)) := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_iInf, mulVecLin_apply,
      dotProductBilin_apply_apply, funext_iff, mulVec_apply, Pi.zero_apply, row_of]
  have hrange : LinearMap.range (of v)ᴴ.mulVecLin = Submodule.span R (Set.range v) := by
    rw [conjTranspose_eq_transpose_of_trivial, range_mulVecLin, col_transpose, row_of]
  rw [← hker, ← hrange]
  exact (of v).isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose.symm

end StarOrderedFieldFamilies

/-- The conjugate transpose of a matrix over a field with a star ring structure has the same
rank. -/
@[simp]
theorem rank_conjTranspose_of_field {R : Type*} [Field R] [StarRing R] {m n : Type*} [Finite m]
    [Finite n] (A : Matrix m n R) : Aᴴ.rank = A.rank := by
  have h : Aᴴ = (A.map (starRingEnd R))ᵀ := rfl
  rw [h, rank_transpose, rank_map]

/-- The difference of two Hermitian dilations has twice the rank of the difference of the
underlying rectangular matrices. -/
theorem rank_fromBlocks_zero_conjTranspose_zero_sub {R : Type*} [Field R] [StarRing R]
    {m n : Type*} [Finite m] [Finite n] (A B : Matrix m n R) :
    (fromBlocks 0 A Aᴴ 0 - fromBlocks 0 B Bᴴ 0).rank = 2 * (A - B).rank := by
  simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero, add_zero,
    ← conjTranspose_neg, ← conjTranspose_add, rank_fromBlocks_zero₁₁_zero₂₂,
    rank_conjTranspose_of_field, two_mul]

section StarField

variable {R : Type*} [Field R] [StarRing R] {m n : Type*} [Finite m] [Fintype n]

/-- The rank of the difference of two Gram matrices `X * Xᴴ` and `Y * Yᴴ` is at most twice the
rank of the difference of the factors. -/
theorem rank_mul_conjTranspose_self_sub_mul_conjTranspose_self_le (X Y : Matrix m n R) :
    (X * Xᴴ - Y * Yᴴ).rank ≤ 2 * (X - Y).rank := by
  have h : X * Xᴴ - Y * Yᴴ = (X - Y) * Xᴴ + Y * (X - Y)ᴴ := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [h, two_mul]
  refine (rank_add_le _ _).trans (add_le_add (rank_mul_le_left _ _) ?_)
  exact (rank_mul_le_right _ _).trans (rank_conjTranspose_of_field _).le

end StarField
end Matrix

open Matrix in
/-- **Self-adjoint operators split off their common kernel.** Over a star-ordered field, let `f`
be a finite family of endomorphisms whose matrices in a basis `b` are Hermitian, that is, which are
self-adjoint for the Hermitian form making `b` orthonormal. Then their common kernel and the sum of
their ranges are complementary. This is
`Matrix.isCompl_iInf_ker_mulVecLin_iSup_range_mulVecLin_conjTranspose` read in the basis `b`. -/
theorem LinearMap.isCompl_iInf_ker_iSup_range_of_isHermitian_toMatrix {R V ι P : Type*} [Field R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [AddCommGroup V] [Module R V] [Fintype ι]
    [DecidableEq ι] [Finite P] (b : Module.Basis ι R V) (f : P → V →ₗ[R] V)
    (hf : ∀ p, (LinearMap.toMatrix b b (f p)).IsHermitian) :
    IsCompl (⨅ p, LinearMap.ker (f p)) (⨆ p, LinearMap.range (f p)) := by
  let e := Submodule.orderIsoMapComap b.equivFun.symm
  -- In the coordinates of `b`, each `f p` is multiplication by its matrix.
  have hcoord (p : P) (x : V) :
      LinearMap.toMatrix b b (f p) *ᵥ b.equivFun x = b.equivFun (f p x) := by
    simpa using LinearMap.toMatrix_mulVec_repr b b (f p) x
  have hker (p : P) :
      LinearMap.ker (f p) = e (LinearMap.ker (LinearMap.toMatrix b b (f p)).mulVecLin) := by
    ext x
    simp [e, Submodule.mem_map_equiv, LinearMap.toMatrix_mulVec_repr]
  have hrange (p : P) :
      LinearMap.range (f p) = e (LinearMap.range (LinearMap.toMatrix b b (f p))ᴴ.mulVecLin) := by
    rw [(hf p).eq]
    ext x
    rw [Submodule.orderIsoMapComap_apply, Submodule.mem_map_equiv, LinearEquiv.symm_symm]
    refine ⟨fun ⟨y, hy⟩ => ⟨b.equivFun y, by rw [mulVecLin_apply, hcoord, hy]⟩,
      fun ⟨z, hz⟩ => ⟨b.equivFun.symm z, b.equivFun.injective ?_⟩⟩
    rw [← hcoord, LinearEquiv.apply_symm_apply, ← hz, mulVecLin_apply]
  simp only [hker, hrange, ← e.map_iInf, ← e.map_iSup]
  exact e.isCompl (Matrix.isCompl_iInf_ker_mulVecLin_iSup_range_mulVecLin_conjTranspose _)
