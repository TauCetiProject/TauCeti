/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.Hermitian
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.OpNorm
public import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.OpNorm
import TauCeti.Analysis.InnerProductSpace.Trace.OpNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Analysis.RCLike.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL

/-!
# The `ℓ²` operator norm as a normed real algebra

Mathlib's scoped `ℓ²` operator norm (`Matrix.Norms.L2Operator`) makes `Matrix n n 𝕜` a normed
`𝕜`-algebra, for `𝕜 = ℝ` or `ℂ` (any `RCLike` field). Results about continuous functional
calculi and the exponential stated over `ℝ` additionally need a normed `ℝ`-algebra structure on
`Matrix n n 𝕜`. This file provides it, extending the existing `ℝ`-algebra structure on matrices
rather than restricting scalars, so that no algebra diamond arises.

## Main definitions

* `Matrix.l2OpNormedSpaceReal`: `Matrix m n 𝕜` with the `ℓ²` operator norm, as a normed
  `ℝ`-space.
* `Matrix.l2OpNormedAlgebraReal`: `Matrix n n 𝕜` with the `ℓ²` operator norm, as a normed
  `ℝ`-algebra.

## Main results

* `Matrix.l2_opNorm_map_star`, `Matrix.l2_opNorm_transpose`: entrywise conjugation and
  transposition preserve the Euclidean operator norm.
* `Matrix.l2_opNorm_kronecker_le`: the operator norm of a rectangular Kronecker product is at
  most the product of the operator norms of its factors.

* `Matrix.opNorm_toEuclideanLin`: the operator-norm unitarily invariant seminorm of
  `A.toEuclideanLin` equals the scoped `ℓ²` operator norm of `A`, and
  `Matrix.norm_toContinuousLinearMap_toEuclideanLin`: so does the operator norm of the continuous
  linear map `A.toEuclideanLin`.
* `Matrix.isometry_toEuclideanLin_trans_toContinuousLinearMap`: sending a matrix to its continuous
  linear map between Euclidean spaces is an isometry for the operator norms.
* `Matrix.l2_opNorm_eq_singularValues_zero`: the scoped `ℓ²` operator norm is the largest
  singular value of `Matrix.toEuclideanLin A`.
* `Matrix.l2_opNorm_le_of_forall_norm_mulVec_le`: an operator norm bound from a bound on every
  matrix-vector product.
* `Matrix.l2_opNorm_single`: the norm of a rectangular matrix unit.
* `Matrix.l2_opNorm_one_le`: an identity bound that also applies to empty matrices.
* `Matrix.norm_trace_le_card_mul_l2_opNorm`, `Matrix.norm_normalized_trace_le_l2_opNorm`, and
  `Matrix.PosSemidef.norm_trace_mul_le_re_trace_mul_l2_opNorm`: trace, normalized trace, and
  positive-semidefinite trace-pairing bounds.
* `Matrix.l2_opNorm_mul_conjTranspose_self`: the operator norm of `A * Aᴴ` is `‖A‖ * ‖A‖`.
* `Matrix.l2_opNorm_eq_of_mul_eq_mul`: if `A * V = W * B`, where `V * Vᴴ = c • 1` and
  `Wᴴ * W = c • 1` with `c ≠ 0`, then `‖A‖ = ‖B‖`. So
  `Matrix.l2_opNorm_mul_of_conjTranspose_mul_self_eq_one` and
  `Matrix.l2_opNorm_mul_of_mul_conjTranspose_self_eq_one`: multiplication by a matrix with
  orthonormal columns on the left, or orthonormal rows on the right, preserves the operator norm.
* `Matrix.l2_opNorm_add_sq_le_of_mul_conjTranspose_eq_zero`: for matrices with orthogonal rows,
  `‖X + Y‖² ≤ ‖X‖² + ‖Y‖²`, and
  `Matrix.l2_opNorm_add_sq_le_of_conjTranspose_mul_add_conjTranspose_mul_eq_zero`: the same
  bound when `Xᴴ * Y + Yᴴ * X = 0`.
* `IsStarProjection.l2_opNorm_mul_le_left` and `IsStarProjection.l2_opNorm_mul_le_right`:
  multiplication by a star projection does not increase the operator norm.
* `Matrix.l2_opNorm_diagonal_le` and `Matrix.l2_opNorm_pow_le`: bounds for diagonal matrices and
  for powers, also for empty index types.
* `Matrix.l2_opNorm_submatrix_le` and `Matrix.l2_opNorm_submatrix_one_le`: restricting rows and
  columns along injective maps does not increase the operator norm; in particular, a submatrix of
  the identity along injective maps has operator norm at most one.
* `Matrix.l2_opNorm_submatrix_equiv`: reindexing rows and columns along equivalences keeps the
  operator norm.
* `Matrix.l2_opNorm_submatrix_sub_one_le`: a principal submatrix is as close to `1` as the matrix.
* `Matrix.apply_diagonal_mul_mul_diagonal_eq_of_mul_mul_le` and
  `Matrix.apply_submatrix_equiv_eq_of_mul_mul_le`: a function of matrices that does not increase
  under multiplication by contractions on both sides is invariant under unimodular diagonal
  matrices on both sides and under permutations of the rows and of the columns.
* `Matrix.l2_opNorm_fromBlocks_zero₁₁_zero₂₂_le`: a block matrix with zero diagonal blocks has
  operator norm at most the sum of the norms of its off-diagonal blocks;
  `Matrix.l2_opNorm_fromBlocks_zero₁₂_zero₂₁_zero₂₂`: zero-padding into the top-left block keeps
  the operator norm.
* `Matrix.eventually_l2_opNorm_le_of_forall_pow`: along a filter, growth bounds on the norms of
  the powers of Hermitian matrices bound their norms.
* `Matrix.sum_sum_norm_sq_le_card_mul_l2_opNorm_sq`: a Frobenius bound by the operator norm, and
  `Matrix.sum_norm_sq_le_l2_opNorm_sq`: a bound on the squared norm of each row, with
  `Matrix.norm_toLp_row_le_l2_opNorm` its Euclidean-norm form; conversely
  `Matrix.l2_opNorm_sq_le_sum_sum_norm_sq`: the operator norm is at most the Frobenius norm.
* `Matrix.norm_apply_mul_apply_le_of_le`: the product of an entry of `A` and an entry of `B` is at
  most the product of bounds of the operator norms of `A` and `B`.
* `Matrix.l2_opNorm_vecMulVec`: the rank-one matrix `u vᵀ` has operator norm `‖u‖₂ ‖v‖₂`. So
  `Matrix.l2_opNorm_replicateRow` and `Matrix.l2_opNorm_replicateCol`: a matrix with a single row
  or a single column `v` has operator norm the Euclidean norm of `v`.
* `Matrix.l2_opNorm_sub_diagonal_diag_le`: zeroing the diagonal of a square matrix at most doubles
  its `ℓ²` operator norm.
* `Matrix.l2_opNorm_map_ofReal`: a real, possibly rectangular, matrix has the same `ℓ²` operator
  norm as a complex matrix.
* `Matrix.sum_norm_sq_mulVec_le` and `Matrix.l2_opNorm_sq_le_iff`: the operator norm through
  square sums. `∑ᵢ |(A a)ᵢ|² ≤ ‖A‖² ∑ⱼ |aⱼ|²` for every vector `a`, and for `C ≥ 0`, `‖A‖² ≤ C`
  exactly when `∑ᵢ |(A a)ᵢ|² ≤ C ∑ⱼ |aⱼ|²` for every `a`. So `‖A‖` is the least nonnegative
  constant `c` with `∑ᵢ |(A a)ᵢ|² ≤ c² ∑ⱼ |aⱼ|²` for all `a`.
  `Matrix.mulVec_dotProduct_mulVec_self_le` is the dot-product form of the first for real
  matrices, and `Matrix.sum_sum_norm_sq_mul_le` is its form for a matrix product:
  `‖A X‖_F² ≤ ‖A‖² ‖X‖_F²`, with the Frobenius norms written as square sums.
* `Matrix.l2_opNorm_blockDiagonal`: a block-diagonal matrix with rectangular blocks has operator
  norm the largest operator norm of its blocks.
* `Matrix.IsHermitian.l2_opNorm_le_of_forall_abs_re_inner_le`: a uniform absolute bound on the
  Hermitian quadratic form bounds the operator norm.
* `Matrix.l2_opNNNorm_le_iff_lipschitzWith_mulVec_add` and
  `Matrix.lipschitzWith_l2_opNNNorm_mulVec_add`: `‖A‖` is the least Lipschitz constant of the
  affine map `x ↦ A x + b` between Euclidean spaces. So `Matrix.lipschitzWith_diagonal_mulVec_iff`:
  the map `x ↦ diagonal a *ᵥ x` is `K`-Lipschitz exactly when every `‖a i‖ ≤ K`.
* `Matrix.l2_opNorm_sq_le_iff_posSemidef`: for `C ≥ 0`, `‖A‖² ≤ C` exactly when
  `C • 1 - Aᴴ * A` is positive semidefinite;
  `Matrix.norm_toContinuousLinearMap_toEuclideanLin_sq_le_iff_posSemidef` is the same criterion
  for the operator norm of `A.toEuclideanLin`. For a rational matrix and a rational `C`,
  `Matrix.l2_opNorm_map_ratCast_sq_le_iff_posSemidef` states the condition over `ℚ`, where a
  rational `LDLᵀ` factorization certifies it exactly.
* `Matrix.forall_sum_norm_sq_mulVec_le_iff_conjTranspose` and
  `Matrix.forall_sum_norm_sq_mulVec_le_iff_vecMul`: the duality principle of the large sieve.
  For `C ≥ 0`, the inequality `∑ᵢ |∑ⱼ Aᵢⱼ aⱼ|² ≤ C ∑ⱼ |aⱼ|²` for all `a` holds exactly when
  `∑ⱼ |∑ᵢ conj(Aᵢⱼ) bᵢ|² ≤ C ∑ᵢ |bᵢ|²` holds for all `b`, and exactly when the same holds without
  the conjugation.
* `ContinuousLinearMap.l2_opNorm_toMatrix`: the matrix of an operator in orthonormal bases has the
  operator norm of the operator.
-/

public section

namespace Matrix

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator InnerProductSpace

/-- The operator-norm unitarily invariant seminorm of `A.toEuclideanLin` equals the scoped `ℓ²`
operator norm of `A`. -/
theorem opNorm_toEuclideanLin {m : Type*} [Fintype m] (A : Matrix m n 𝕜) :
    TauCeti.UnitarilyInvariantSeminorm.opNorm 𝕜
        (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.toEuclideanLin =
      ‖A‖ := by
  rw [TauCeti.UnitarilyInvariantSeminorm.opNorm_apply, Matrix.l2_opNorm_def,
    LinearEquiv.trans_apply]

/-- The operator norm of the continuous linear map `A.toEuclideanLin` equals the scoped `ℓ²`
operator norm of `A`. Statements written through `Matrix.toEuclideanLin`, which open no matrix
norm instance, reach the `ℓ²` operator-norm API through this equality. -/
theorem norm_toContinuousLinearMap_toEuclideanLin {m : Type*} [Fintype m] (A : Matrix m n 𝕜) :
    ‖(toEuclideanLin A).toContinuousLinearMap‖ = ‖A‖ := by
  rw [l2_opNorm_def, LinearEquiv.trans_apply]

/-- Sending a rectangular matrix to its continuous linear map between Euclidean spaces is an
isometry from the scoped `ℓ²` operator norm to the operator norm. -/
theorem isometry_toEuclideanLin_trans_toContinuousLinearMap {m : Type*} [Fintype m] :
    Isometry (toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n) ≪≫ₗ LinearMap.toContinuousLinearMap) :=
  AddMonoidHomClass.isometry_of_norm _ fun A ↦ (l2_opNorm_def A).symm

/-- The scoped `ℓ²` operator norm of a rectangular matrix is its largest singular value,
with singular values indexed from zero and extended by zero. This applies
`LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero` to `A.toEuclideanLin`. -/
theorem l2_opNorm_eq_singularValues_zero {m : Type*} [Fintype m] (A : Matrix m n 𝕜) :
    ‖A‖ = A.toEuclideanLin.singularValues 0 := by
  have hnorm : ‖A‖ = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
    rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
  exact hnorm.trans A.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero

/-- A nonnegative constant bounding every matrix-vector product in the Euclidean norm
also bounds the Euclidean operator norm of the matrix. -/
theorem l2_opNorm_le_of_forall_norm_mulVec_le {m : Type*} [Fintype m] (A : Matrix m n 𝕜)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : EuclideanSpace 𝕜 n, ‖WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)‖ ≤ c * ‖x‖) :
    ‖A‖ ≤ c := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ ?_
  simpa only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply] using h x

/-- A diagonal matrix whose entries have norm at most `r ≥ 0` has operator norm at most `r`. -/
theorem l2_opNorm_diagonal_le {v : n → 𝕜} {r : ℝ} (hr : 0 ≤ r) (hv : ∀ i, ‖v i‖ ≤ r) :
    ‖diagonal v‖ ≤ r := by
  rw [l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hr).2 hv

/-- The norm of the identity is at most one, also when the index type is empty. -/
theorem l2_opNorm_one_le : ‖(1 : Matrix n n 𝕜)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one]
  exact l2_opNorm_diagonal_le zero_le_one fun _ => by simp

/-- The norm of a power is at most the power of the norm, also for the zeroth power and empty
index types. -/
theorem l2_opNorm_pow_le (M : Matrix n n 𝕜) (k : ℕ) : ‖M ^ k‖ ≤ ‖M‖ ^ k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simpa using l2_opNorm_one_le
  · exact norm_pow_le' M hk

/-- The trace is bounded by the dimension times the Euclidean operator norm. -/
theorem norm_trace_le_card_mul_l2_opNorm (M : Matrix n n 𝕜) :
    ‖M.trace‖ ≤ (Fintype.card n : ℝ) * ‖M‖ := by
  have h := ContinuousLinearMap.norm_traceCLM_le
    (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) M)
  simpa only [TauCeti.traceCLM_apply, trace_toEuclideanCLM, finrank_euclideanSpace,
    l2_opNorm_toEuclideanCLM] using h

/-- The Euclidean operator norm of `A * Aᴴ` is `‖A‖ * ‖A‖`, for a possibly rectangular `A`.
Mathlib's `Matrix.l2_opNorm_conjTranspose_mul_self` is the form for `Aᴴ * A`. -/
theorem l2_opNorm_mul_conjTranspose_self {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n 𝕜) : ‖A * Aᴴ‖ = ‖A‖ * ‖A‖ := by
  simpa only [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] using
    l2_opNorm_conjTranspose_mul_self Aᴴ

/-- **Intertwined matrices have the same operator norm.** Let `V` have orthogonal rows and `W`
orthogonal columns, all of the same squared length `c ≠ 0`: `V * Vᴴ = c • 1` and
`Wᴴ * W = c • 1`. If `A * V = W * B`, then `A` and `B` have the same Euclidean operator norm.

For square `V` and `W` these are `√c` times unitary matrices, and `A = c⁻¹ • W * B * Vᴴ` is
`B` multiplied by a unitary matrix on each side. In general the four matrices may be rectangular,
and `A` and `B` need not have the same size. A typical instance is a matrix block-diagonalized by
a Fourier basis, with `V` and `W` Kronecker products of an identity with an unnormalized Fourier
matrix. -/
theorem l2_opNorm_eq_of_mul_eq_mul {m m' n' : Type*} [Fintype m] [Fintype m'] [DecidableEq m']
    [Fintype n'] [DecidableEq n'] {A : Matrix m n 𝕜} {B : Matrix m' n' 𝕜} {V : Matrix n n' 𝕜}
    {W : Matrix m m' 𝕜} {c : 𝕜} (hc : c ≠ 0) (hV : V * Vᴴ = c • 1) (hW : Wᴴ * W = c • 1)
    (h : A * V = W * B) : ‖A‖ = ‖B‖ := by
  classical
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hV' : ‖V‖ * ‖V‖ ≤ ‖c‖ := by
    rw [← l2_opNorm_mul_conjTranspose_self, hV, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg c) l2_opNorm_one_le
  have hW' : ‖W‖ * ‖W‖ ≤ ‖c‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, hW, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg c) l2_opNorm_one_le
  -- `‖W‖ * ‖V‖ ≤ ‖c‖`, the factor by which the norm can grow through `W` and `V`.
  have hWV : ‖W‖ * ‖V‖ ≤ ‖c‖ := by
    rw [mul_self_le_mul_self_iff (by positivity) hc'.le]
    calc ‖W‖ * ‖V‖ * (‖W‖ * ‖V‖) = ‖W‖ * ‖W‖ * (‖V‖ * ‖V‖) := by ring
      _ ≤ ‖c‖ * ‖c‖ := mul_le_mul hW' hV' (by positivity) hc'.le
  apply le_antisymm
  · -- `c • A = W * B * Vᴴ`.
    refine le_of_mul_le_mul_left ?_ hc'
    calc ‖c‖ * ‖A‖ = ‖W * B * Vᴴ‖ := by
          rw [← norm_smul, ← h, Matrix.mul_assoc, hV, Matrix.mul_smul, Matrix.mul_one]
      _ ≤ ‖W‖ * ‖B‖ * ‖V‖ := by
          rw [← l2_opNorm_conjTranspose V]
          exact (l2_opNorm_mul _ _).trans <|
            mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖W‖ * ‖V‖ * ‖B‖ := by ring
      _ ≤ ‖c‖ * ‖B‖ := mul_le_mul_of_nonneg_right hWV (norm_nonneg _)
  · -- `c • B = Wᴴ * A * V`.
    refine le_of_mul_le_mul_left ?_ hc'
    calc ‖c‖ * ‖B‖ = ‖Wᴴ * A * V‖ := by
          rw [← norm_smul, Matrix.mul_assoc, h, ← Matrix.mul_assoc, hW, Matrix.smul_mul,
            Matrix.one_mul]
      _ ≤ ‖W‖ * ‖A‖ * ‖V‖ := by
          rw [← l2_opNorm_conjTranspose W]
          exact (l2_opNorm_mul _ _).trans <|
            mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖W‖ * ‖V‖ * ‖A‖ := by ring
      _ ≤ ‖c‖ * ‖A‖ := mul_le_mul_of_nonneg_right hWV (norm_nonneg _)

/-- Left multiplication by a matrix `U` with orthonormal columns, `Uᴴ * U = 1`, preserves the
Euclidean operator norm of a possibly rectangular matrix. For unitary `U` and square `A` this is
`CStarRing.norm_coe_unitary_mul`. -/
theorem l2_opNorm_mul_of_conjTranspose_mul_self_eq_one {l m : Type*} [Fintype l] [Fintype m]
    [DecidableEq m] {U : Matrix l m 𝕜} (hU : Uᴴ * U = 1) (A : Matrix m n 𝕜) :
    ‖U * A‖ = ‖A‖ :=
  l2_opNorm_eq_of_mul_eq_mul one_ne_zero (by simp) (by rw [hU, one_smul]) (Matrix.mul_one _)

/-- Right multiplication by a matrix `V` with orthonormal rows, `V * Vᴴ = 1`, preserves the
Euclidean operator norm of a possibly rectangular matrix. For unitary `V` and square `A` this is
`CStarRing.norm_mul_coe_unitary`. -/
theorem l2_opNorm_mul_of_mul_conjTranspose_self_eq_one {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq p] {V : Matrix n p 𝕜} (hV : V * Vᴴ = 1) (A : Matrix m n 𝕜) :
    ‖A * V‖ = ‖A‖ := by
  classical
  exact (l2_opNorm_eq_of_mul_eq_mul one_ne_zero (by rw [hV, one_smul]) (by simp)
    (Matrix.one_mul _).symm).symm

/-- **Matrices with orthogonal rows.** If every row of `X` is orthogonal to every row of `Y`, that
is `X * Yᴴ = 0`, then `‖X + Y‖² ≤ ‖X‖² + ‖Y‖²` in the Euclidean operator norm. -/
theorem l2_opNorm_add_sq_le_of_mul_conjTranspose_eq_zero {m : Type*} [Fintype m]
    {X Y : Matrix m n 𝕜} (hXY : X * Yᴴ = 0) : ‖X + Y‖ ^ 2 ≤ ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by
  classical
  have hYX : Y * Xᴴ = 0 := by simpa using congrArg conjTranspose hXY
  have h : (X + Y) * (X + Y)ᴴ = X * Xᴴ + Y * Yᴴ := by
    rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hXY, hYX, add_zero,
      zero_add]
  simpa only [sq, ← l2_opNorm_mul_conjTranspose_self, h] using norm_add_le _ _

/-- **Matrices with a skew-Hermitian cross Gram matrix.** If `Xᴴ * Y + Yᴴ * X = 0`, the Gram
matrix of `X + Y` is `Xᴴ * X + Yᴴ * Y`, so `‖X + Y‖² ≤ ‖X‖² + ‖Y‖²` in the Euclidean operator norm.
For real matrices this hypothesis is the tangency condition `Xᵀ Y + Yᵀ X = 0` of the Stiefel
manifold at `X`; no condition on `Xᴴ * X` is needed. -/
theorem l2_opNorm_add_sq_le_of_conjTranspose_mul_add_conjTranspose_mul_eq_zero {m : Type*}
    [Fintype m] {X Y : Matrix m n 𝕜} (hXY : Xᴴ * Y + Yᴴ * X = 0) :
    ‖X + Y‖ ^ 2 ≤ ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by
  have h : (X + Y)ᴴ * (X + Y) = Xᴴ * X + Yᴴ * Y := by
    rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      eq_neg_of_add_eq_zero_left hXY]
    abel
  simpa only [sq, ← l2_opNorm_conjTranspose_mul_self, h] using norm_add_le _ _

/-- Left multiplication by a star projection does not increase the Euclidean operator norm. -/
theorem _root_.IsStarProjection.l2_opNorm_mul_le_left {m : Type*} [Fintype m]
    {P : Matrix m m 𝕜} (hP : IsStarProjection P) (X : Matrix m n 𝕜) : ‖P * X‖ ≤ ‖X‖ := by
  classical
  exact (l2_opNorm_mul P X).trans <|
    mul_le_of_le_one_left (norm_nonneg X) (hP.norm_le (E := Matrix m m 𝕜))

/-- Right multiplication by a star projection does not increase the Euclidean operator norm. -/
theorem _root_.IsStarProjection.l2_opNorm_mul_le_right {m : Type*} [Fintype m] {P : Matrix n n 𝕜}
    (hP : IsStarProjection P) (X : Matrix m n 𝕜) : ‖X * P‖ ≤ ‖X‖ :=
  (l2_opNorm_mul X P).trans <|
    mul_le_of_le_one_right (norm_nonneg X) (hP.norm_le (E := Matrix n n 𝕜))

omit [Fintype n] in
/-- Selecting rows and columns of the identity along injective maps gives a matrix of `ℓ²` operator
norm at most one. -/
theorem l2_opNorm_submatrix_one_le {l o : Type*} [Fintype l] [Fintype o] [DecidableEq o]
    {e : l → n} {f : o → n} (he : Function.Injective e) (hf : Function.Injective f) :
    ‖(1 : Matrix n n 𝕜).submatrix e f‖ ≤ 1 := by
  classical
  set A : Matrix l o 𝕜 := (1 : Matrix n n 𝕜).submatrix e f
  have hAA : A * Aᴴ = diagonal fun i ↦ if ∃ j, e i = f j then (1 : 𝕜) else 0 := by
    ext i i'
    by_cases hii' : i = i'
    · subst hii'
      by_cases hex : ∃ j, e i = f j
      · obtain ⟨j₀, hj₀⟩ := hex
        simp [A, Matrix.mul_apply, Matrix.one_apply, hj₀, hf.eq_iff]
      · simp only [A, Matrix.mul_apply, submatrix_apply, conjTranspose_apply, Matrix.one_apply,
          diagonal_apply_eq, hex, ↓reduceIte]
        exact Finset.sum_eq_zero fun j _ ↦ by
          have hne : e i ≠ f j := fun h ↦ hex ⟨j, h⟩
          simp [hne]
    · simp only [A, Matrix.mul_apply, submatrix_apply, conjTranspose_apply, Matrix.one_apply,
        diagonal_apply_ne _ hii']
      exact Finset.sum_eq_zero fun j _ ↦ by
        by_cases h1 : e i = f j
        · have h2 : e i' ≠ f j := fun h2 ↦ hii' (he (h1.trans h2.symm))
          simp [h1, h2]
        · simp [h1]
  have hle : ‖A * Aᴴ‖ ≤ 1 := by
    rw [hAA]
    exact l2_opNorm_diagonal_le zero_le_one fun i ↦ by split_ifs <;> simp
  rw [l2_opNorm_mul_conjTranspose_self] at hle
  nlinarith [norm_nonneg A]

/-- Restricting the rows and columns of a matrix along injective maps does not increase its `ℓ²`
operator norm. In particular every block of a block matrix has norm at most that of the whole
matrix. -/
theorem l2_opNorm_submatrix_le {l m o : Type*} [Fintype l] [Fintype m] [Fintype o]
    [DecidableEq o] (A : Matrix m n 𝕜) {e : l → m} {f : o → n} (he : Function.Injective e)
    (hf : Function.Injective f) : ‖A.submatrix e f‖ ≤ ‖A‖ := by
  classical
  -- The restriction is `A` between a row selection and the adjoint of a column selection.
  have hA : A.submatrix e f =
      (1 : Matrix m m 𝕜).submatrix e id * A * ((1 : Matrix n n 𝕜).submatrix f id)ᴴ := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [hA]
  calc _ ≤ ‖(1 : Matrix m m 𝕜).submatrix e id‖ * ‖A‖ *
        ‖((1 : Matrix n n 𝕜).submatrix f id)ᴴ‖ :=
        (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖A‖ * 1 := by
      rw [l2_opNorm_conjTranspose]
      gcongr
      exacts [l2_opNorm_submatrix_one_le he Function.injective_id,
        l2_opNorm_submatrix_one_le hf Function.injective_id]
    _ = ‖A‖ := by ring

/-- Reindexing the rows and columns of a matrix along equivalences keeps its `ℓ²` operator norm. -/
@[simp]
theorem l2_opNorm_submatrix_equiv {l m o : Type*} [Fintype l] [Fintype m] [Fintype o]
    [DecidableEq o] (A : Matrix m n 𝕜) (e : l ≃ m) (f : o ≃ n) : ‖A.submatrix e f‖ = ‖A‖ :=
  le_antisymm (l2_opNorm_submatrix_le A e.injective f.injective) <| by
    simpa using l2_opNorm_submatrix_le (A.submatrix e f) e.symm.injective f.symm.injective

/-- Restricting a square matrix to the same rows and columns along an injective map does not move
it away from `1`: `‖M.submatrix e e - 1‖ ≤ ‖M - 1‖`. -/
theorem l2_opNorm_submatrix_sub_one_le {l : Type*} [Fintype l] [DecidableEq l] (M : Matrix n n 𝕜)
    {e : l → n} (he : Function.Injective e) : ‖M.submatrix e e - 1‖ ≤ ‖M - 1‖ := by
  have heq : M.submatrix e e - 1 = (M - 1).submatrix e e := by
    simp only [submatrix_sub, Pi.sub_apply, submatrix_one _ he]
  rw [heq]
  exact l2_opNorm_submatrix_le (M - 1) he he

section Contraction

variable {α : Type*} [PartialOrder α] {f : Matrix n n 𝕜 → α}

/-- A function of matrices that does not increase under multiplication by `ℓ²` contractions on
both sides is invariant under multiplication by unimodular diagonal matrices on both sides. -/
theorem apply_diagonal_mul_mul_diagonal_eq_of_mul_mul_le
    (hf : ∀ B A C : Matrix n n 𝕜, ‖B‖ ≤ 1 → ‖C‖ ≤ 1 → f (B * A * C) ≤ f A)
    {u v : n → 𝕜} (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) (A : Matrix n n 𝕜) :
    f (diagonal u * A * diagonal v) = f A := by
  have hU {w : n → 𝕜} (hw : ∀ i, ‖w i‖ = 1) : diagonal w ∈ unitary (Matrix n n 𝕜) :=
    diagonal_mem_unitary.2 (Pi.mem_unitary_iff.2 fun i ↦
      TauCeti.RCLike.mem_unitary_iff_norm_eq_one.2 (hw i))
  have hd {w : n → 𝕜} (hw : ∀ i, ‖w i‖ = 1) : ‖diagonal w‖ ≤ 1 :=
    l2_opNorm_diagonal_le zero_le_one fun i ↦ (hw i).le
  have hstar {w : n → 𝕜} (hw : ∀ i, ‖w i‖ = 1) : ∀ i, ‖star w i‖ = 1 := by
    simpa using hw
  refine le_antisymm (hf _ _ _ (hd hu) (hd hv)) ?_
  have h₁ := Unitary.star_mul_self_of_mem (hU hu)
  have h₂ := Unitary.mul_star_self_of_mem (hU hv)
  rw [star_eq_conjTranspose, diagonal_conjTranspose] at h₁ h₂
  have hA : A = diagonal (star u) * (diagonal u * A * diagonal v) * diagonal (star v) := by
    simp only [← Matrix.mul_assoc, h₁, Matrix.one_mul]
    rw [Matrix.mul_assoc, h₂, Matrix.mul_one]
  conv_lhs => rw [hA]
  exact hf _ _ _ (hd (hstar hu)) (hd (hstar hv))

/-- A function of matrices that does not increase under multiplication by `ℓ²` contractions on
both sides is invariant under permutations of the rows and of the columns. -/
theorem apply_submatrix_equiv_eq_of_mul_mul_le
    (hf : ∀ B A C : Matrix n n 𝕜, ‖B‖ ≤ 1 → ‖C‖ ≤ 1 → f (B * A * C) ≤ f A)
    (e₁ e₂ : n ≃ n) (A : Matrix n n 𝕜) : f (A.submatrix e₁ e₂) = f A := by
  have hP (e : n ≃ n) : ‖(1 : Matrix n n 𝕜).submatrix e id‖ ≤ 1 :=
    l2_opNorm_submatrix_one_le e.injective Function.injective_id
  have hle (e₁ e₂ : n ≃ n) (A : Matrix n n 𝕜) : f (A.submatrix e₁ e₂) ≤ f A := by
    -- The permuted matrix is `A` between a permutation matrix and the adjoint of another.
    have hA : A.submatrix e₁ e₂ =
        (1 : Matrix n n 𝕜).submatrix e₁ id * A * ((1 : Matrix n n 𝕜).submatrix e₂ id)ᴴ := by
      ext i j
      simp [Matrix.mul_apply, Matrix.one_apply]
    rw [hA]
    exact hf _ _ _ (hP e₁) (by rw [l2_opNorm_conjTranspose]; exact hP e₂)
  refine le_antisymm (hle e₁ e₂ A) ?_
  simpa using hle e₁.symm e₂.symm (A.submatrix e₁ e₂)

end Contraction

/-- A square block matrix with zero diagonal blocks has operator norm at most the sum of the
norms of its off-diagonal blocks: it is the sum of the two blocks, each placed by partial
isometries. -/
theorem l2_opNorm_fromBlocks_zero₁₁_zero₂₂_le {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m n 𝕜) (C : Matrix n m 𝕜) : ‖fromBlocks 0 B C 0‖ ≤ ‖B‖ + ‖C‖ := by
  set E₁ : Matrix m (m ⊕ n) 𝕜 := (1 : Matrix (m ⊕ n) (m ⊕ n) 𝕜).submatrix Sum.inl id
  set E₂ : Matrix n (m ⊕ n) 𝕜 := (1 : Matrix (m ⊕ n) (m ⊕ n) 𝕜).submatrix Sum.inr id
  have hE₁ : ‖E₁‖ ≤ 1 :=
    (l2_opNorm_submatrix_le _ Sum.inl_injective Function.injective_id).trans l2_opNorm_one_le
  have hE₂ : ‖E₂‖ ≤ 1 :=
    (l2_opNorm_submatrix_le _ Sum.inr_injective Function.injective_id).trans l2_opNorm_one_le
  have hsplit : fromBlocks 0 B C 0 = E₁ᴴ * B * E₂ + E₂ᴴ * C * E₁ := by
    ext (x | x) (y | y) <;> simp [E₁, E₂, Matrix.mul_apply, Matrix.one_apply]
  rw [hsplit]
  calc _ ≤ ‖E₁ᴴ * B * E₂‖ + ‖E₂ᴴ * C * E₁‖ := norm_add_le _ _
    _ ≤ ‖E₁ᴴ‖ * ‖B‖ * ‖E₂‖ + ‖E₂ᴴ‖ * ‖C‖ * ‖E₁‖ := by
      gcongr <;> exact (l2_opNorm_mul _ _).trans (by gcongr; exact l2_opNorm_mul _ _)
    _ ≤ 1 * ‖B‖ * 1 + 1 * ‖C‖ * 1 := by
      rw [l2_opNorm_conjTranspose, l2_opNorm_conjTranspose]
      gcongr
    _ = ‖B‖ + ‖C‖ := by ring

/-- Zero-padding a matrix `A` into the top-left block does not change its `ℓ²` operator norm. -/
@[simp]
theorem l2_opNorm_fromBlocks_zero₁₂_zero₂₁_zero₂₂ {m p q : Type*} [Fintype m] [Fintype p]
    [Fintype q] [DecidableEq q] (A : Matrix m n 𝕜) :
    ‖fromBlocks A (0 : Matrix m q 𝕜) (0 : Matrix p n 𝕜) (0 : Matrix p q 𝕜)‖ = ‖A‖ := by
  classical
  refine le_antisymm ?_ ?_
  · -- The padded matrix is `E₁ A E₂` for two coordinate inclusions of norm at most `1`.
    set E₁ : Matrix (m ⊕ p) m 𝕜 := (1 : Matrix (m ⊕ p) (m ⊕ p) 𝕜).submatrix id Sum.inl
    set E₂ : Matrix n (n ⊕ q) 𝕜 := (1 : Matrix (n ⊕ q) (n ⊕ q) 𝕜).submatrix Sum.inl id
    have hE₁ : ‖E₁‖ ≤ 1 :=
      (l2_opNorm_submatrix_le _ Function.injective_id Sum.inl_injective).trans l2_opNorm_one_le
    have hE₂ : ‖E₂‖ ≤ 1 :=
      (l2_opNorm_submatrix_le _ Sum.inl_injective Function.injective_id).trans l2_opNorm_one_le
    have hsplit : fromBlocks A (0 : Matrix m q 𝕜) (0 : Matrix p n 𝕜) (0 : Matrix p q 𝕜) =
        E₁ * A * E₂ := by
      ext (x | x) (y | y) <;> simp [E₁, E₂, Matrix.mul_apply, Matrix.one_apply]
    rw [hsplit]
    calc ‖E₁ * A * E₂‖ ≤ ‖E₁‖ * ‖A‖ * ‖E₂‖ :=
          (l2_opNorm_mul _ _).trans (by gcongr; exact l2_opNorm_mul _ _)
      _ ≤ 1 * ‖A‖ * 1 := by gcongr
      _ = ‖A‖ := by ring
  · -- `A` is the top-left block of the padded matrix.
    have hA : (fromBlocks A (0 : Matrix m q 𝕜) (0 : Matrix p n 𝕜) (0 : Matrix p q 𝕜)).submatrix
        Sum.inl Sum.inl = A := by
      ext i j
      simp
    simpa only [hA] using l2_opNorm_submatrix_le
      (fromBlocks A (0 : Matrix m q 𝕜) (0 : Matrix p n 𝕜) (0 : Matrix p q 𝕜))
      Sum.inl_injective Sum.inl_injective

/-- **Norms from powers.** If Hermitian matrices satisfy `‖M ^ k‖ ≤ C * (k + 1) ^ d * s ^ k + δ`
eventually along a filter, for every `k` and `δ > 0`, then `‖M‖ ≤ t` eventually for every `t > s`,
since `‖M ^ (2 ^ m)‖ = ‖M‖ ^ (2 ^ m)` and polynomial factors are negligible against
`(t / s) ^ k`. -/
theorem eventually_l2_opNorm_le_of_forall_pow {ι : Type*} {F : Filter ι} {m : ι → Type*}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] {M : (i : ι) → Matrix (m i) (m i) 𝕜}
    (hM : ∀ i, (M i).IsHermitian) {C s t : ℝ} {d : ℕ} (hs : 0 < s) (hst : s < t)
    (h : ∀ k : ℕ, ∀ δ > 0, ∀ᶠ i in F, ‖M i ^ k‖ ≤ C * ((k : ℝ) + 1) ^ d * s ^ k + δ) :
    ∀ᶠ i in F, ‖M i‖ ≤ t := by
  -- Enlarging `C` to `max C 0` keeps the hypothesis.
  obtain ⟨C, hC, h⟩ : ∃ C' ≥ 0, ∀ k : ℕ, ∀ δ > 0,
      ∀ᶠ i in F, ‖M i ^ k‖ ≤ C' * ((k : ℝ) + 1) ^ d * s ^ k + δ :=
    ⟨max C 0, le_max_right _ _, fun k δ hδ ↦ (h k δ hδ).mono fun i hi ↦
      hi.trans (by gcongr; exact le_max_left _ _)⟩
  have hq : 1 < t / s := (one_lt_div hs).2 hst
  -- Polynomial factors are negligible against `(t / s) ^ k`.
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt d hq).const_mul (C * 2 ^ d + 1)
  rw [mul_zero] at hlim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
  set k := 2 ^ (N + 1)
  have hk₁ : 1 ≤ k := Nat.one_le_two_pow
  have hkN : N ≤ k := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have hkey : (C * ((k : ℝ) + 1) ^ d + 1) * s ^ k ≤ t ^ k := by
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
    have hpoly : C * ((k : ℝ) + 1) ^ d + 1 ≤ (C * 2 ^ d + 1) * (k : ℝ) ^ d := by
      have h2k : ((k : ℝ) + 1) ^ d ≤ 2 ^ d * (k : ℝ) ^ d := by
        rw [← mul_pow]; gcongr; linarith
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ d := one_le_pow₀ hk
      nlinarith
    have hratio := hN k hkN
    rw [mul_div_assoc', div_lt_one (by positivity), div_pow] at hratio
    rw [lt_div_iff₀ (by positivity)] at hratio
    nlinarith [pow_pos hs k]
  filter_upwards [h k (s ^ k) (by positivity)] with i hi
  have hpow : ‖M i‖ ^ k = ‖M i ^ k‖ := ((hM i).isSelfAdjoint.norm_pow_two_pow (N + 1)).symm
  refine le_of_pow_le_pow_left₀ (n := k) (pow_ne_zero (N + 1) two_ne_zero) (hs.trans hst).le ?_
  rw [hpow]
  linarith

/-- The squared Frobenius norm of a rectangular matrix is at most its number of rows times
its squared Euclidean operator norm. Empty row and column types are allowed. -/
theorem sum_sum_norm_sq_le_card_mul_l2_opNorm_sq {m : Type*} [Fintype m]
    (A : Matrix m n 𝕜) :
    ∑ i, ∑ j, ‖A i j‖ ^ 2 ≤ (Fintype.card m : ℝ) * ‖A‖ ^ 2 := by
  classical
  calc
    ∑ i, ∑ j, ‖A i j‖ ^ 2 = RCLike.re (A * Aᴴ).trace :=
      (re_trace_mul_conjTranspose_self A).symm
    _ ≤ ‖(A * Aᴴ).trace‖ := RCLike.re_le_norm _
    _ ≤ (Fintype.card m : ℝ) * ‖A * Aᴴ‖ := norm_trace_le_card_mul_l2_opNorm _
    _ = (Fintype.card m : ℝ) * ‖A‖ ^ 2 := by rw [l2_opNorm_mul_conjTranspose_self, sq]

/-- The sum of squared entry norms over any set of positions is at most the row count times
the squared Euclidean operator norm. -/
theorem sum_norm_sq_le_card_mul_l2_opNorm_sq {m : Type*} [Fintype m]
    (A : Matrix m n 𝕜) (s : Finset (m × n)) :
    ∑ p ∈ s, ‖A p.1 p.2‖ ^ 2 ≤ (Fintype.card m : ℝ) * ‖A‖ ^ 2 := by
  classical
  calc
    _ ≤ ∑ p ∈ (Finset.univ : Finset m) ×ˢ (Finset.univ : Finset n), ‖A p.1 p.2‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ ↦ by simp) (fun _ _ _ ↦ sq_nonneg _)
    _ = ∑ i, ∑ j, ‖A i j‖ ^ 2 := Finset.sum_product _ _ _
    _ ≤ _ := A.sum_sum_norm_sq_le_card_mul_l2_opNorm_sq

/-- The product of an entry of `A` and an entry of `B`, for rectangular matrices of any sizes, is at
most the product of bounds of their Euclidean operator norms. -/
theorem norm_apply_mul_apply_le_of_le {m p q : Type*} [Fintype m] [Fintype p] [Fintype q]
    [DecidableEq q] {A : Matrix m n 𝕜} {B : Matrix p q 𝕜} {a b : ℝ} (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b)
    (i : m) (j : n) (k : p) (l : q) : ‖A i j * B k l‖ ≤ a * b :=
  norm_mul_le_of_le ((norm_apply_le_l2_opNorm A i j).trans hA)
    ((norm_apply_le_l2_opNorm B k l).trans hB)

/-- The squared norm of a row is at most the squared Euclidean operator norm. -/
theorem sum_norm_sq_le_l2_opNorm_sq {m : Type*} [Fintype m] (A : Matrix m n 𝕜) (i : m) :
    ∑ j, ‖A i j‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  have h := (A.submatrix (fun _ : Unit ↦ i) id).sum_sum_norm_sq_le_card_mul_l2_opNorm_sq
  have hA := l2_opNorm_submatrix_le A (e := fun _ : Unit ↦ i) (fun _ _ _ ↦ Subsingleton.elim _ _)
    Function.injective_id
  simp only [submatrix_apply, id_eq, Fintype.univ_unit, Finset.sum_singleton, Fintype.card_unit,
    Nat.cast_one, one_mul] at h
  exact h.trans (pow_le_pow_left₀ (norm_nonneg _) hA 2)

/-- Each row `A i` has Euclidean norm at most the `ℓ²` operator norm of `A`. -/
theorem norm_toLp_row_le_l2_opNorm {m : Type*} [Fintype m] (A : Matrix m n 𝕜) (i : m) :
    ‖WithLp.toLp 2 (A i)‖ ≤ ‖A‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  simpa [EuclideanSpace.norm_sq_eq] using A.sum_norm_sq_le_l2_opNorm_sq i

/-- The absolute normalized trace is at most the Euclidean operator norm, including in dimension
zero. -/
theorem norm_normalized_trace_le_l2_opNorm (M : Matrix n n 𝕜) :
    ‖((Fintype.card n : ℕ) : 𝕜)⁻¹ * M.trace‖ ≤ ‖M‖ := by
  by_cases hn : Nonempty n
  · let : Nonempty n := hn
    have hcard : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
    rw [norm_mul, norm_inv, RCLike.norm_natCast]
    exact (inv_mul_le_iff₀ hcard).2 (norm_trace_le_card_mul_l2_opNorm M)
  · have : IsEmpty n := not_nonempty_iff.mp hn
    simp

open scoped Matrix.Norms.L2Operator in
/-- `Matrix m n 𝕜` with the `ℓ²` operator norm, as a normed `ℝ`-space. It extends the existing
real scalar action rather than restricting scalars, so that no module diamond arises. -/
protected noncomputable abbrev l2OpNormedSpaceReal {m : Type*} [Fintype m] :
    NormedSpace ℝ (Matrix m n 𝕜) where
  norm_smul_le r A := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) r A]
    exact (norm_smul_le _ _).trans_eq (by rw [RCLike.norm_ofReal, Real.norm_eq_abs])

open scoped Matrix.Norms.L2Operator in
/-- `Matrix n n 𝕜` with the `ℓ²` operator norm, as a normed `ℝ`-algebra. It extends the existing
`ℝ`-algebra structure rather than restricting scalars, so that no algebra diamond arises; its
norm bound is that of `Matrix.l2OpNormedSpaceReal`. -/
protected noncomputable abbrev l2OpNormedAlgebraReal : NormedAlgebra ℝ (Matrix n n 𝕜) where
  __ := (inferInstance : Algebra ℝ (Matrix n n 𝕜))
  norm_smul_le := Matrix.l2OpNormedSpaceReal.norm_smul_le

/-- Removing the diagonal of a square matrix increases its `ℓ²` operator norm by at most a factor
of `2`. -/
theorem l2_opNorm_sub_diagonal_diag_le (A : Matrix n n 𝕜) :
    ‖A - diagonal A.diag‖ ≤ 2 * ‖A‖ := by
  have hdiag : ‖(diagonal A.diag : Matrix n n 𝕜)‖ ≤ ‖A‖ := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun i ↦ A.norm_apply_le_l2_opNorm i i
  linarith [norm_sub_le A (diagonal A.diag)]

/-! ### The operator norm through square sums, and large-sieve duality

In the large sieve, `A` is a matrix of values of exponentials or characters, and the duality
principle exchanges the roles of the frequencies and the sample points. It is
`Matrix.l2_opNorm_conjTranspose`, `‖Aᴴ‖ = ‖A‖`, read through the characterization of the norm by
square sums. The constant `C` is assumed nonnegative throughout: for `C < 0` an inequality
`∑ᵢ |(A a)ᵢ|² ≤ C ∑ⱼ |aⱼ|²` for all `a` can hold only when there are no nonzero vectors `a`. -/

/-- The square-sum form of the operator norm inequality:
`∑ᵢ |(A a)ᵢ|² ≤ ‖A‖² ∑ⱼ |aⱼ|²`. -/
theorem sum_norm_sq_mulVec_le {m : Type*} [Fintype m] (A : Matrix m n 𝕜) (a : n → 𝕜) :
    ∑ i, ‖(A *ᵥ a) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ j, ‖a j‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec (WithLp.toLp 2 a)) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
  simpa using h

/-- Multiplication by `A` on the left increases the sum of the squared entries of a matrix by at
most the factor `‖A‖²`. -/
theorem sum_sum_norm_sq_mul_le {m l : Type*} [Fintype m] [Fintype l] (A : Matrix m n 𝕜)
    (X : Matrix n l 𝕜) :
    ∑ i, ∑ j, ‖(A * X) i j‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j ↦ ‖X i j‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa only [← col_mul_eq_mulVec_col, col_apply] using sum_norm_sq_mulVec_le A (X.col j)

open scoped ComplexOrder in
/-- For a positive semidefinite matrix `P` and any matrix `X`, the trace of `P * X` is bounded
in norm by `RCLike.re P.trace * ‖X‖` in the Euclidean operator norm. -/
theorem PosSemidef.norm_trace_mul_le_re_trace_mul_l2_opNorm {P : Matrix n n 𝕜}
    (hP : P.PosSemidef) (X : Matrix n n 𝕜) :
    ‖(P * X).trace‖ ≤ RCLike.re P.trace * ‖X‖ := by
  obtain ⟨S, rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.1 hP
  have hS : ∑ i, ∑ j, ‖Sᴴ i j‖ ^ 2 = RCLike.re (Sᴴ * S).trace := by
    rw [trace_mul_comm, re_trace_mul_conjTranspose_self, Finset.sum_comm]
    simp [conjTranspose_apply]
  have hSX : ∑ i, ∑ j, ‖(S * X) i j‖ ^ 2 ≤ ‖X‖ ^ 2 * RCLike.re (Sᴴ * S).trace := by
    have heq : ∑ i, ∑ j, ‖(S * X) i j‖ ^ 2 = ∑ i, ∑ j, ‖(Xᴴ * Sᴴ) i j‖ ^ 2 := by
      rw [← conjTranspose_mul, Finset.sum_comm]
      simp [conjTranspose_apply]
    rw [heq, ← hS, ← l2_opNorm_conjTranspose X]
    exact sum_sum_norm_sq_mul_le Xᴴ Sᴴ
  have htr : 0 ≤ RCLike.re (Sᴴ * S).trace := by
    rw [← hS]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc ‖(Sᴴ * S * X).trace‖
      = ‖(Sᴴ * (S * X)).trace‖ := by rw [Matrix.mul_assoc]
    _ ≤ √(∑ i, ∑ j, ‖Sᴴ i j‖ ^ 2) * √(∑ i, ∑ j, ‖(S * X) i j‖ ^ 2) :=
        norm_trace_mul_le_sqrt_mul_sqrt Sᴴ (S * X)
    _ ≤ √(RCLike.re (Sᴴ * S).trace) * √(‖X‖ ^ 2 * RCLike.re (Sᴴ * S).trace) := by
        rw [hS]; gcongr
    _ = √(RCLike.re (Sᴴ * S).trace) * (‖X‖ * √(RCLike.re (Sᴴ * S).trace)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    _ = RCLike.re (Sᴴ * S).trace * ‖X‖ := by
        rw [mul_left_comm, Real.mul_self_sqrt htr, mul_comm]

/-- The dot-product form of `Matrix.sum_norm_sq_mulVec_le` for real matrices:
`(A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ ‖A‖² (x ⬝ᵥ x)`. -/
theorem mulVec_dotProduct_mulVec_self_le {m : Type*} [Fintype m] (A : Matrix m n ℝ)
    (x : n → ℝ) : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ ‖A‖ ^ 2 * (x ⬝ᵥ x) := by
  simpa only [Real.norm_eq_abs, sq_abs, dotProduct, ← sq] using A.sum_norm_sq_mulVec_le x

/-- A constant `C ≥ 0` bounds the square of the `ℓ²` operator norm of `A` exactly when
`∑ᵢ |(A a)ᵢ|² ≤ C ∑ⱼ |aⱼ|²` for every vector `a`. -/
theorem l2_opNorm_sq_le_iff {m : Type*} [Fintype m] {A : Matrix m n 𝕜} {C : ℝ} (hC : 0 ≤ C) :
    ‖A‖ ^ 2 ≤ C ↔ ∀ a : n → 𝕜, ∑ i, ‖(A *ᵥ a) i‖ ^ 2 ≤ C * ∑ j, ‖a j‖ ^ 2 := by
  refine ⟨fun h a ↦ (A.sum_norm_sq_mulVec_le a).trans
    (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)), fun h ↦ ?_⟩
  have hA : ‖A‖ ≤ √C := by
    rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_sqrt_of_forall_sq_norm_le _ fun x ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa using h (WithLp.ofLp x)
  exact (Real.le_sqrt (norm_nonneg _) hC).1 hA

/-- A Hermitian matrix whose quadratic form satisfies `|re ⟪A x, x⟫| ≤ C ‖x‖²` for every `x`,
with `C ≥ 0`, has Euclidean operator norm at most `C`. -/
theorem IsHermitian.l2_opNorm_le_of_forall_abs_re_inner_le {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace 𝕜 n, |RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜| ≤ C * ‖x‖ ^ 2) :
    ‖A‖ ≤ C := by
  have hT : (LinearMap.toContinuousLinearMap A.toEuclideanLin :
      EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n).IsSymmetric := by
    rw [LinearMap.coe_toContinuousLinearMap]
    exact isSymmetric_toEuclideanLin_iff.mpr hA
  rw [l2_opNorm_def, LinearEquiv.trans_apply]
  exact ContinuousLinearMap.norm_le_of_forall_norm_eq_one_abs_re_inner_map_self_le _ hT hC
    fun x hx ↦ by simpa [hx] using h x

/-- The squared Euclidean operator norm of a rectangular matrix is at most its squared Frobenius
norm, the sum of its squared entry norms. -/
theorem l2_opNorm_sq_le_sum_sum_norm_sq {m : Type*} [Fintype m] (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  refine (l2_opNorm_sq_le_iff (by positivity)).2 fun a ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    ‖(A *ᵥ a) i‖ ^ 2 ≤ (∑ j, ‖A i j‖ * ‖a j‖) ^ 2 := by
      gcongr
      simpa only [mulVec, dotProduct, norm_mul] using norm_sum_le Finset.univ fun j ↦ A i j * a j
    _ ≤ (∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖a j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- A block-diagonal matrix with rectangular blocks `M k` has `ℓ²` operator norm the largest
`ℓ²` operator norm of its blocks, that is the sup norm of the family `M` (`0` when there are no
blocks). This is the `ℓ²` counterpart of Mathlib's `Matrix.linfty_opNorm_blockDiagonal`. -/
@[simp]
theorem l2_opNorm_blockDiagonal {m o : Type*} [Fintype m] [Fintype o] [DecidableEq o]
    (M : o → Matrix m n 𝕜) : ‖blockDiagonal M‖ = ‖M‖ := by
  refine le_antisymm ?_ ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k ↦ ?_)
  · -- The blocks act on disjoint sets of coordinates, so the square sums split block by block.
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg M) two_ne_zero).1 <|
      (l2_opNorm_sq_le_iff (sq_nonneg _)).2 fun a ↦ ?_
    have hblock (i : m) (k : o) :
        (blockDiagonal M *ᵥ a) (i, k) = (M k *ᵥ fun j ↦ a (j, k)) i := by
      simp [mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type_right, ite_mul]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [hblock]
    calc ∑ i, ‖(M k *ᵥ fun j ↦ a (j, k)) i‖ ^ 2 ≤ ‖M k‖ ^ 2 * ∑ j, ‖a (j, k)‖ ^ 2 :=
          sum_norm_sq_mulVec_le _ _
      _ ≤ ‖M‖ ^ 2 * ∑ j, ‖a (j, k)‖ ^ 2 := by
          gcongr
          exact norm_le_pi_norm M k
  · -- Each block is the submatrix of the block-diagonal matrix on its own rows and columns.
    have hk : (blockDiagonal M).submatrix (fun i ↦ (i, k)) (fun j ↦ (j, k)) = M k :=
      congrFun (blockDiag_blockDiagonal M) k
    rw [← hk]
    exact l2_opNorm_submatrix_le _ (Prod.mk_left_injective k) (Prod.mk_left_injective k)

/-- The `ℓ²` operator norm of a block-diagonal matrix is the sup norm of its family of blocks,
as nonnegative reals. -/
@[simp]
theorem l2_opNNNorm_blockDiagonal {m o : Type*} [Fintype m] [Fintype o] [DecidableEq o]
    (M : o → Matrix m n 𝕜) : ‖blockDiagonal M‖₊ = ‖M‖₊ :=
  NNReal.eq <| l2_opNorm_blockDiagonal M

/-! The next lemmas are the `ℓ²` operator norm counterparts of Mathlib's
`Matrix.frobenius_norm_replicateRow`, `Matrix.frobenius_norm_replicateCol`,
`Matrix.linfty_opNorm_replicateRow` and `Matrix.linfty_opNorm_replicateCol`, and follow their
API, with `nnNorm` versions. The rank-one formula transports Mathlib's
`InnerProductSpace.norm_rankOne` along `InnerProductSpace.symm_toEuclideanLin_rankOne`. -/

/-- The rank-one matrix `u vᵀ` has `ℓ²` operator norm `‖u‖₂ ‖v‖₂`: it is the matrix of the
operator `x ↦ ⟪conj v, x⟫ u` on Euclidean space. -/
@[simp]
theorem l2_opNorm_vecMulVec {m : Type*} [Fintype m] (u : m → 𝕜) (v : n → 𝕜) :
    ‖vecMulVec u v‖ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  have h := InnerProductSpace.symm_toEuclideanLin_rankOne (WithLp.toLp 2 u)
    (WithLp.toLp 2 (star v))
  simp only [star_star] at h
  rw [← h, l2_opNorm_def, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    ← LinearMap.coe_toContinuousLinearMap_symm, LinearEquiv.apply_symm_apply,
    InnerProductSpace.norm_rankOne]
  simp [EuclideanSpace.norm_eq]

/-- The `nnNorm` form of `Matrix.l2_opNorm_vecMulVec`. -/
@[simp]
theorem l2_opNNNorm_vecMulVec {m : Type*} [Fintype m] (u : m → 𝕜) (v : n → 𝕜) :
    ‖vecMulVec u v‖₊ = ‖WithLp.toLp 2 u‖₊ * ‖WithLp.toLp 2 v‖₊ :=
  NNReal.eq <| l2_opNorm_vecMulVec u v

/-- The `ℓ²` operator norm of a matrix with a single row `v` is the Euclidean norm of `v`: the
functional `x ↦ v ⬝ᵥ x` on Euclidean space has dual norm `‖v‖₂`. -/
@[simp]
theorem l2_opNorm_replicateRow {ι : Type*} [Fintype ι] [Unique ι] (v : n → 𝕜) :
    ‖replicateRow ι v‖ = ‖WithLp.toLp 2 v‖ := by
  rw [← one_vecMulVec, l2_opNorm_vecMulVec]
  simp [EuclideanSpace.norm_eq]

/-- The `nnNorm` form of `Matrix.l2_opNorm_replicateRow`. -/
@[simp]
theorem l2_opNNNorm_replicateRow {ι : Type*} [Fintype ι] [Unique ι] (v : n → 𝕜) :
    ‖replicateRow ι v‖₊ = ‖WithLp.toLp 2 v‖₊ :=
  NNReal.eq <| l2_opNorm_replicateRow v

/-- The `ℓ²` operator norm of a matrix with a single column `v` is the Euclidean norm of `v`. -/
@[simp]
theorem l2_opNorm_replicateCol {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι] [Unique ι]
    (v : m → 𝕜) : ‖replicateCol ι v‖ = ‖WithLp.toLp 2 v‖ := by
  rw [← vecMulVec_one, l2_opNorm_vecMulVec]
  simp [EuclideanSpace.norm_eq]

/-- The `nnNorm` form of `Matrix.l2_opNorm_replicateCol`. -/
@[simp]
theorem l2_opNNNorm_replicateCol {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]
    [Unique ι] (v : m → 𝕜) : ‖replicateCol ι v‖₊ = ‖WithLp.toLp 2 v‖₊ :=
  NNReal.eq <| l2_opNorm_replicateCol v

/-- Entrywise conjugation preserves the Euclidean operator norm. -/
@[simp]
theorem l2_opNorm_map_star {m : Type*} [Fintype m] (A : Matrix m n 𝕜) :
    ‖A.map (starRingEnd 𝕜)‖ = ‖A‖ := by
  have h (M : Matrix m n 𝕜) : ‖M.map star‖ ≤ ‖M‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    apply (l2_opNorm_sq_le_iff (sq_nonneg ‖M‖)).mpr
    intro a
    have he (i : m) : ‖(M.map star *ᵥ a) i‖ = ‖(M *ᵥ star a) i‖ := by
      have hi := congrArg norm ((starRingEnd 𝕜).map_mulVec M (star a) i)
      simpa [Function.comp_def] using hi.symm
    simpa only [he, Pi.star_apply, norm_star] using M.sum_norm_sq_mulVec_le (star a)
  simpa only [RCLike.star_def] using le_antisymm (h A)
    (by simpa [Matrix.map_map, Function.comp_def] using h (A.map star))

/-- Transposition preserves the Euclidean operator norm. -/
@[simp]
theorem l2_opNorm_transpose {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n 𝕜) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← l2_opNorm_conjTranspose Aᵀ, transpose_conjTranspose]
  simpa only [RCLike.star_def] using l2_opNorm_map_star A

omit [DecidableEq n] in
/-- **Large-sieve duality.** For a rectangular matrix `A` and `C ≥ 0`, the inequality
`∑ᵢ |∑ⱼ Aᵢⱼ aⱼ|² ≤ C ∑ⱼ |aⱼ|²` holds for every `a` exactly when
`∑ⱼ |∑ᵢ conj(Aᵢⱼ) bᵢ|² ≤ C ∑ᵢ |bᵢ|²` holds for every `b`. Both say `‖A‖² ≤ C`. -/
theorem forall_sum_norm_sq_mulVec_le_iff_conjTranspose {m : Type*} [Fintype m]
    (A : Matrix m n 𝕜) {C : ℝ} (hC : 0 ≤ C) :
    (∀ a : n → 𝕜, ∑ i, ‖(A *ᵥ a) i‖ ^ 2 ≤ C * ∑ j, ‖a j‖ ^ 2) ↔
      ∀ b : m → 𝕜, ∑ j, ‖(Aᴴ *ᵥ b) j‖ ^ 2 ≤ C * ∑ i, ‖b i‖ ^ 2 := by
  classical
  rw [← l2_opNorm_sq_le_iff hC, ← l2_opNorm_sq_le_iff hC, l2_opNorm_conjTranspose]

omit [DecidableEq n] in
/-- **Large-sieve duality**, without conjugation: for a rectangular matrix `A` and `C ≥ 0`, the
inequality `∑ᵢ |∑ⱼ Aᵢⱼ aⱼ|² ≤ C ∑ⱼ |aⱼ|²` holds for every `a` exactly when
`∑ⱼ |∑ᵢ bᵢ Aᵢⱼ|² ≤ C ∑ᵢ |bᵢ|²` holds for every `b`. This is the form of the duality lemma in
K. S. Kedlaya, *Notes on analytic number theory*, Chapter 15, Lemma 15.4. -/
theorem forall_sum_norm_sq_mulVec_le_iff_vecMul {m : Type*} [Fintype m] (A : Matrix m n 𝕜)
    {C : ℝ} (hC : 0 ≤ C) :
    (∀ a : n → 𝕜, ∑ i, ‖(A *ᵥ a) i‖ ^ 2 ≤ C * ∑ j, ‖a j‖ ^ 2) ↔
      ∀ b : m → 𝕜, ∑ j, ‖(b ᵥ* A) j‖ ^ 2 ≤ C * ∑ i, ‖b i‖ ^ 2 := by
  have hstar (b : m → 𝕜) : ∑ j, ‖(Aᴴ *ᵥ star b) j‖ ^ 2 = ∑ j, ‖(b ᵥ* A) j‖ ^ 2 := by
    simp [← star_vecMul]
  have hnorm (b : m → 𝕜) : ∑ i, ‖(star b) i‖ ^ 2 = ∑ i, ‖b i‖ ^ 2 := by simp
  rw [forall_sum_norm_sq_mulVec_le_iff_conjTranspose A hC]
  refine ⟨fun h b ↦ ?_, fun h b ↦ ?_⟩
  · rw [← hstar b, ← hnorm b]
    exact h (star b)
  · have h' := h (star b)
    rwa [← hstar (star b), star_star, hnorm b] at h'

/-! ### Lipschitz constants of affine maps, and a semidefinite form of the norm bound -/

/-- **The `ℓ²` operator norm is the least Lipschitz constant of an affine map.** For a constant
`K ≥ 0`, the affine map `x ↦ A x + b` between Euclidean spaces is `K`-Lipschitz if and only if
`‖A‖ ≤ K`. -/
theorem l2_opNNNorm_le_iff_lipschitzWith_mulVec_add {m : Type*} [Fintype m] (A : Matrix m n 𝕜)
    (b : m → 𝕜) {K : NNReal} :
    ‖A‖₊ ≤ K ↔ LipschitzWith K fun x : EuclideanSpace 𝕜 n ↦ WithLp.toLp 2 (A *ᵥ x.ofLp + b) := by
  have h : (fun x : EuclideanSpace 𝕜 n ↦ WithLp.toLp 2 (A *ᵥ x.ofLp + b)) =
      (· + WithLp.toLp 2 b) ∘ A.toEuclideanLin.toContinuousLinearMap := by
    ext x : 1
    simp [toLpLin_apply]
  rw [h, (isometry_add_right _).lipschitzWith_iff,
    ← ContinuousLinearMap.opNorm_le_iff_lipschitzWith, l2_opNNNorm_def]
  exact NNReal.coe_le_coe.symm

/-- The affine map `x ↦ A x + b` between Euclidean spaces is `‖A‖`-Lipschitz, for the `ℓ²`
operator norm `‖A‖`. -/
theorem lipschitzWith_l2_opNNNorm_mulVec_add {m : Type*} [Fintype m] (A : Matrix m n 𝕜)
    (b : m → 𝕜) :
    LipschitzWith ‖A‖₊ fun x : EuclideanSpace 𝕜 n ↦ WithLp.toLp 2 (A *ᵥ x.ofLp + b) :=
  (l2_opNNNorm_le_iff_lipschitzWith_mulVec_add A b).1 le_rfl

/-- The diagonal map `x ↦ diagonal a *ᵥ x` on Euclidean space is `K`-Lipschitz exactly when every
entry of `a` has norm at most `K`. So the largest of these norms is its least Lipschitz
constant. -/
theorem lipschitzWith_diagonal_mulVec_iff {a : n → 𝕜} {K : NNReal} :
    LipschitzWith K (fun x : EuclideanSpace 𝕜 n ↦ WithLp.toLp 2 (diagonal a *ᵥ x.ofLp)) ↔
      ∀ i, ‖a i‖ ≤ K := by
  have h := (l2_opNNNorm_le_iff_lipschitzWith_mulVec_add (diagonal a) 0 (K := K)).symm
  rw [l2_opNNNorm_diagonal, pi_nnNorm_le_iff] at h
  simpa only [add_zero, ← NNReal.coe_le_coe, coe_nnNorm] using h

open scoped ComplexOrder in
/-- **A semidefinite certificate for the `ℓ²` operator norm.** For `C ≥ 0`, the square of the
`ℓ²` operator norm of `A` is at most `C` if and only if `C • 1 - Aᴴ * A` is positive semidefinite.
For a real matrix `Aᴴ = Aᵀ`, so a Gram factorization `C • 1 - Aᵀ * A = Bᵀ * B` by a real matrix
`B` (positive semidefinite by `Matrix.posSemidef_conjTranspose_mul_self`) bounds `‖A‖` by `√C`.
The hypothesis `0 ≤ C` is needed when `n` is empty, where the matrix is always positive
semidefinite. -/
theorem l2_opNorm_sq_le_iff_posSemidef {m : Type*} [Fintype m] {A : Matrix m n 𝕜} {C : ℝ}
    (hC : 0 ≤ C) : ‖A‖ ^ 2 ≤ C ↔ (C • 1 - Aᴴ * A).PosSemidef := by
  have hH : (C • 1 - Aᴴ * A).IsHermitian :=
    (isHermitian_one.smul (IsSelfAdjoint.all C)).sub (isHermitian_conjTranspose_mul_self A)
  rw [l2_opNorm_sq_le_iff hC, posSemidef_iff_dotProduct_mulVec, and_iff_right hH]
  refine forall_congr' fun a ↦ ?_
  -- The quadratic form of `C • 1 - Aᴴ * A` at `a` is `C ‖a‖² - ‖A a‖²`, a real number.
  have q : star a ⬝ᵥ ((C • 1 - Aᴴ * A) *ᵥ a) =
      ((C * ∑ j, ‖a j‖ ^ 2 - ∑ i, ‖(A *ᵥ a) i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [sub_mulVec, dotProduct_sub, star_dotProduct_conjTranspose_mul_mulVec, smul_mulVec,
      one_mulVec, dotProduct_smul]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul,
      RCLike.real_smul_eq_coe_mul]
    push_cast
    ring
  rw [q, RCLike.ofReal_nonneg, sub_nonneg]

open scoped ComplexOrder in
/-- **A semidefinite certificate for the operator norm of `A.toEuclideanLin`.** This is
`Matrix.l2_opNorm_sq_le_iff_posSemidef` with the operator norm written through
`Matrix.toEuclideanLin`, the form for statements that open no matrix norm instance: for `C ≥ 0`,
`‖A‖_op² ≤ C` if and only if `C • 1 - Aᴴ * A` is positive semidefinite. -/
theorem norm_toContinuousLinearMap_toEuclideanLin_sq_le_iff_posSemidef {m : Type*} [Fintype m]
    {A : Matrix m n 𝕜} {C : ℝ} (hC : 0 ≤ C) :
    ‖(toEuclideanLin A).toContinuousLinearMap‖ ^ 2 ≤ C ↔ (C • 1 - Aᴴ * A).PosSemidef := by
  rw [norm_toContinuousLinearMap_toEuclideanLin, l2_opNorm_sq_le_iff_posSemidef hC]

/-- **Rational certificates for the `ℓ²` operator norm.** For a rational matrix `A` and a rational
`c ≥ 0`, the `ℓ²` operator norm of `A`, as a real matrix, satisfies `‖A‖ ^ 2 ≤ c` if and only if
the rational matrix `c • 1 - Aᵀ * A` is positive semidefinite. Combined with
`Matrix.posSemidef_iff_exists_LDL`, a bound `‖A‖ ≤ √c` is thus certified exactly, over `ℚ`, by a
factorization `c • 1 - Aᵀ * A = L * diagonal d * Lᵀ` with rational `L` and `d ≥ 0`, and every true
bound of this form has such a certificate. The hypothesis `0 ≤ c` is needed when `n` is empty. -/
theorem l2_opNorm_map_ratCast_sq_le_iff_posSemidef {m : Type*} [Fintype m] {A : Matrix m n ℚ}
    {c : ℚ} (hc : 0 ≤ c) : ‖A.map ((↑) : ℚ → ℝ)‖ ^ 2 ≤ c ↔ (c • 1 - Aᵀ * A).PosSemidef := by
  have h : (c • 1 - Aᵀ * A).map ((↑) : ℚ → ℝ) = (c : ℝ) • 1 - (A.map (↑))ᴴ * A.map (↑) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, apply_ite]
  rw [l2_opNorm_sq_le_iff_posSemidef (Rat.cast_nonneg.2 hc), ← h, posSemidef_map_ratCast_iff]

section OfReal

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **A real matrix has the same `ℓ²` operator norm over `ℂ`**: its norm as an operator
`ℂⁿ → ℂᵐ` is its norm as an operator `ℝⁿ → ℝᵐ`. -/
@[simp]
theorem l2_opNorm_map_ofReal (S : Matrix m n ℝ) : ‖S.map ((↑) : ℝ → ℂ)‖ = ‖S‖ := by
  refine le_antisymm ?_ ?_
  · rw [l2_opNorm_def (S.map _)]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    rw [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', toLpLin_apply]
    -- Split `v = a + i b` with real `a` and `b`: `‖S v‖² = ‖S a‖² + ‖S b‖²`.
    let a : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ (v i).re
    let b : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ (v i).im
    have ha : ‖(WithLp.toLp 2 (S *ᵥ WithLp.ofLp a) : EuclideanSpace ℝ m)‖ ≤ ‖S‖ * ‖a‖ :=
      l2_opNorm_mulVec S a
    have hb : ‖(WithLp.toLp 2 (S *ᵥ WithLp.ofLp b) : EuclideanSpace ℝ m)‖ ≤ ‖S‖ * ‖b‖ :=
      l2_opNorm_mulVec S b
    have hv : ‖v‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, a, b, ← Finset.sum_add_distrib, Real.norm_eq_abs,
        sq_abs, Complex.sq_norm, Complex.normSq_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hSv : ‖(WithLp.toLp 2 (S.map ((↑) : ℝ → ℂ) *ᵥ WithLp.ofLp v) : EuclideanSpace ℂ m)‖ ^ 2 =
        ‖(WithLp.toLp 2 (S *ᵥ WithLp.ofLp a) : EuclideanSpace ℝ m)‖ ^ 2 +
          ‖(WithLp.toLp 2 (S *ᵥ WithLp.ofLp b) : EuclideanSpace ℝ m)‖ ^ 2 := by
      have hcoord (i : m) :
          (S.map ((↑) : ℝ → ℂ) *ᵥ WithLp.ofLp v) i = ∑ j, (S i j : ℂ) * v j := by
        simp [mulVec, dotProduct]
      simp only [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib, Real.norm_eq_abs,
        sq_abs, Complex.sq_norm, Complex.normSq_apply, hcoord]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hre : (∑ j, ((S i j : ℂ) * v j)).re = (S *ᵥ WithLp.ofLp a) i := by
        simp [mulVec, dotProduct, Complex.re_sum, a]
      have him : (∑ j, ((S i j : ℂ) * v j)).im = (S *ᵥ WithLp.ofLp b) i := by
        simp [mulVec, dotProduct, Complex.im_sum, b]
      rw [hre, him]
      ring
    have h0 := norm_nonneg S
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, hSv, mul_pow, hv]
    nlinarith [norm_nonneg (WithLp.toLp 2 (S *ᵥ WithLp.ofLp a) : EuclideanSpace ℝ m),
      norm_nonneg (WithLp.toLp 2 (S *ᵥ WithLp.ofLp b) : EuclideanSpace ℝ m),
      mul_nonneg h0 (norm_nonneg a), mul_nonneg h0 (norm_nonneg b)]
  · rw [l2_opNorm_def S]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', toLpLin_apply]
    -- A real vector has the same norm as a complex vector.
    let xc : EuclideanSpace ℂ n := WithLp.toLp 2 fun i ↦ (x i : ℂ)
    have hx : ‖xc‖ = ‖x‖ := by
      simp [EuclideanSpace.norm_eq, xc, Complex.norm_real]
    have hSx : ‖(WithLp.toLp 2 (S.map ((↑) : ℝ → ℂ) *ᵥ WithLp.ofLp xc) : EuclideanSpace ℂ m)‖ =
        ‖(WithLp.toLp 2 (S *ᵥ WithLp.ofLp x) : EuclideanSpace ℝ m)‖ := by
      simp [EuclideanSpace.norm_eq, xc, mulVec, dotProduct, ← Complex.ofReal_mul,
        ← Complex.ofReal_sum]
    rw [← hSx, ← hx]
    exact l2_opNorm_mulVec _ xc
end OfReal

/-- The Euclidean operator norm of a matrix with a single possibly nonzero entry is the norm
of that entry. -/
@[simp]
theorem l2_opNorm_single {m n 𝕜 : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [RCLike 𝕜]
    (i : m) (j : n) (a : 𝕜) : ‖single i j a‖ = ‖a‖ := by
  have hs : ‖single i j a‖ * ‖single i j a‖ = ‖a‖ * ‖a‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, conjTranspose_single, single_mul_single_same,
      ← diagonal_single, l2_opNorm_diagonal]
    rw [Pi.norm_single, norm_mul, norm_star]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa [pow_two] using hs)


open scoped Kronecker in
/-- The Euclidean operator norm of a rectangular Kronecker product is at most the product
of the Euclidean operator norms. Empty row and column types are allowed. -/
theorem l2_opNorm_kronecker_le {m n p q 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype p]
    [Fintype q] [DecidableEq n] [DecidableEq q] (A : Matrix m n 𝕜) (B : Matrix p q 𝕜) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow]
  apply (l2_opNorm_sq_le_iff (mul_nonneg (sq_nonneg _) (sq_nonneg _))).mpr
  intro v
  let w (r : n) (i : p) := (B *ᵥ fun j ↦ v (r, j)) i
  have he (i : m) (k : p) : ((A ⊗ₖ B) *ᵥ v) (i, k) = (A *ᵥ fun r ↦ w r k) i := by
    simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, w,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  calc
    ∑ i, ‖((A ⊗ₖ B) *ᵥ v) i‖ ^ 2 = ∑ k, ∑ i, ‖(A *ᵥ fun r ↦ w r k) i‖ ^ 2 := by
      simp only [Fintype.sum_prod_type, he]
      exact Finset.sum_comm
    _ ≤ ∑ k, ‖A‖ ^ 2 * ∑ r, ‖w r k‖ ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ A.sum_norm_sq_mulVec_le _
    _ = ‖A‖ ^ 2 * ∑ r, ∑ k, ‖w r k‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ‖A‖ ^ 2 * ∑ r, ‖B‖ ^ 2 * ∑ j, ‖v (r, j)‖ ^ 2 := by
      gcongr with r
      exact B.sum_norm_sq_mulVec_le _
    _ = (‖A‖ ^ 2 * ‖B‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
      simp [Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

end Matrix

namespace ContinuousLinearMap

variable {m n 𝕜 E F : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

open Matrix
open scoped Matrix.Norms.L2Operator

/-- **The matrix of an operator in orthonormal bases has the operator norm of the operator.** For
orthonormal bases `b` of `E` and `c` of `F`, the `ℓ²` operator norm of the matrix of
`f : E →L[𝕜] F` in `b` and `c` is the operator norm of `f`: as an operator between Euclidean
spaces, the matrix is `f` composed with the linear isometries `b.repr⁻¹` and `c.repr`. -/
@[simp]
theorem l2_opNorm_toMatrix (f : E →L[𝕜] F) (b : OrthonormalBasis n 𝕜 E)
    (c : OrthonormalBasis m 𝕜 F) :
    ‖LinearMap.toMatrix b.toBasis c.toBasis (f : E →ₗ[𝕜] F)‖ = ‖f‖ := by
  have h : (toEuclideanLin.trans LinearMap.toContinuousLinearMap)
      (LinearMap.toMatrix b.toBasis c.toBasis (f : E →ₗ[𝕜] F)) =
      (c.repr.toLinearIsometry.toContinuousLinearMap.comp f).comp
        b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext1 x
    obtain ⟨x, rfl⟩ := b.repr.surjective x
    ext i
    have h := congrFun (LinearMap.toMatrix_mulVec_repr b.toBasis c.toBasis (f : E →ₗ[𝕜] F) x) i
    rw [show ⇑(b.toBasis.repr x) = (b.repr x).ofLp from funext (b.coe_toBasis_repr_apply x)] at h
    simpa using h
  rw [l2_opNorm_def, h, opNorm_comp_linearIsometryEquiv,
    LinearIsometry.norm_toContinuousLinearMap_comp]

end ContinuousLinearMap
