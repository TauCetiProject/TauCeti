/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Vectorized matrices: linear structure and Kronecker quadratic forms

Column-stacking vectorization `Matrix.vec` is a linear equivalence between `m × n` matrices and
functions on `n × m`, whose inverse puts `v (j, i)` at entry `(i, j)`.

The bilinear and sesquilinear forms of a Kronecker product `V ⊗ₖ U` on column-stacked matrices
are traces, and its range consists of the column-stacked matrices `U * X * Vᵀ`.
For positive semidefinite `U` and `V`, this makes `trace (Tᵀ * U * T * V)` nonnegative, and for
positive definite `U` and `V` and nonzero `T`, `trace (Tᴴ * U * T * V)` is positive.

## Main results

* `Matrix.vecLinearEquiv`: vectorization as a linear equivalence.
* `Matrix.vec_dotProduct_kronecker_mulVec_vec`: the trace formula for the bilinear form of
  `V ⊗ₖ U` on vectorized matrices.
* `Matrix.IsSymm.vec_dotProduct_kronecker_mulVec_vec`: the same formula for symmetric `V`,
  without the transpose.
* `Matrix.star_vec_dotProduct_kronecker_mulVec_vec`: the trace formula for the sesquilinear form
  of `V ⊗ₖ U` on vectorized matrices.
* `Matrix.range_kronecker_mulVec`: the range of `B ⊗ₖ A` on vectorized matrices consists of the
  vectorizations of `A * X * Bᵀ`.
* `Matrix.IsSymm.vec_sub_mem_range_kronecker_mulVec_iff`: for symmetric `V`, `vec (X - M)` lies in
  the range of `V ⊗ₖ U` exactly when `X` lies in the affine set `{M + U * B * V}`.
* `Matrix.IsSymm.toLp_vec_mem_mk'_range_toEuclideanLin_kronecker_iff`: the same in Euclidean
  coordinates, for the affine subspace through `vec M` with direction the range of `V ⊗ₖ U`.
* `Matrix.PosSemidef.trace_transpose_mul_mul_mul_nonneg`: nonnegativity of
  `trace (Tᵀ * U * T * V)` for positive semidefinite `U` and `V`.
* `Matrix.PosDef.trace_conjTranspose_mul_mul_mul_pos`: positivity of `trace (Tᴴ * U * T * V)` for
  positive definite `U` and `V` and nonzero `T`.
* `Matrix.eq_of_star_vec_dotProduct_mulVec_vec`: a matrix acting on column-stacked matrices is
  determined by its sesquilinear form on column-stacked matrices.
-/

public section

open scoped Kronecker Matrix ComplexOrder

namespace Matrix

/-- The Kronecker action on matrices read in row-major order. -/
theorem kronecker_mulVec_uncurry {R i j k l : Type*} [NonUnitalCommSemiring R]
    [Fintype j] [Fintype k] (A : Matrix i j R) (X : Matrix j k R) (C : Matrix l k R) :
    (A ⊗ₖ C) *ᵥ Function.uncurry X = Function.uncurry (A * X * Cᵀ) := by
  have h := kronecker_mulVec_vec C Xᵀ A
  rw [vec_eq_uncurry, vec_eq_uncurry] at h
  -- Refold the transpose so transpose_apply reads both vectorizations in row-major order.
  rw [show C * Xᵀ * Aᵀ = (A * X * Cᵀ)ᵀ by
    rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]] at h
  simpa only [transpose_apply] using h

section LinearEquiv

variable {R m n : Type*} (S : Type*) [Semiring S] [AddCommMonoid R] [Module S R]

/-- Column-stacking vectorization `Matrix.vec` as a linear equivalence. Its inverse puts the
coordinate `v (j, i)` at the entry `(i, j)`. -/
def vecLinearEquiv : Matrix m n R ≃ₗ[S] (n × m → R) where
  toFun := vec
  invFun v := of fun i j ↦ v (j, i)
  map_add' := vec_add
  map_smul' := vec_smul
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem vecLinearEquiv_apply (A : Matrix m n R) : vecLinearEquiv S A = A.vec := (rfl)

@[simp]
theorem vecLinearEquiv_symm_apply (v : n × m → R) (i : m) (j : n) :
    (vecLinearEquiv S).symm v i j = v (j, i) := (rfl)

@[simp]
theorem vec_vecLinearEquiv_symm (v : n × m → R) : ((vecLinearEquiv S).symm v).vec = v := (rfl)

@[simp]
theorem vecLinearEquiv_symm_vec (A : Matrix m n R) : (vecLinearEquiv S).symm A.vec = A := (rfl)

end LinearEquiv

variable {R l m n p : Type*} [Fintype l] [Fintype m] [Fintype n] [Fintype p]

/-- The quadratic form of a Kronecker product on column-stacked matrices is a trace:
`vec A ⬝ᵥ (V ⊗ₖ U) *ᵥ vec B = trace (Aᵀ * U * B * Vᵀ)`. -/
theorem vec_dotProduct_kronecker_mulVec_vec [NonUnitalCommSemiring R]
    (A : Matrix l p R) (U : Matrix l m R) (B : Matrix m n R) (V : Matrix p n R) :
    A.vec ⬝ᵥ (V ⊗ₖ U) *ᵥ B.vec = (Aᵀ * U * B * Vᵀ).trace := by
  rw [Matrix.kronecker_mulVec_vec, Matrix.vec_dotProduct_vec]
  simp only [Matrix.mul_assoc]

/-- For symmetric `V`, the Kronecker quadratic form on column-stacked matrices is
`vec A ⬝ᵥ (V ⊗ₖ U) *ᵥ vec B = trace (Aᵀ * U * B * V)`. -/
theorem IsSymm.vec_dotProduct_kronecker_mulVec_vec [NonUnitalCommSemiring R]
    {V : Matrix n n R} (hV : V.IsSymm) (A : Matrix l n R) (U : Matrix l m R)
    (B : Matrix m n R) : A.vec ⬝ᵥ (V ⊗ₖ U) *ᵥ B.vec = (Aᵀ * U * B * V).trace := by
  rw [Matrix.vec_dotProduct_kronecker_mulVec_vec, hV.eq]

/-- The sesquilinear form of a Kronecker product on column-stacked matrices is a trace:
`star (vec A) ⬝ᵥ (V ⊗ₖ U) *ᵥ vec B = trace (Aᴴ * U * B * Vᵀ)`. -/
theorem star_vec_dotProduct_kronecker_mulVec_vec [NonUnitalCommSemiring R] [Star R]
    (A : Matrix l p R) (U : Matrix l m R) (B : Matrix m n R) (V : Matrix p n R) :
    star A.vec ⬝ᵥ (V ⊗ₖ U) *ᵥ B.vec = (Aᴴ * U * B * Vᵀ).trace := by
  rw [Matrix.kronecker_mulVec_vec, Matrix.star_vec_dotProduct_vec]
  simp only [Matrix.mul_assoc]

omit [Fintype l] [Fintype p] in
/-- The range of a Kronecker product `B ⊗ₖ A` acting on vectors indexed by `n × m` consists of the
column-stacked matrices `A * X * Bᵀ`. -/
theorem range_kronecker_mulVec [NonUnitalCommSemiring R] (A : Matrix l m R) (B : Matrix p n R) :
    Set.range (fun v : n × m → R ↦ (B ⊗ₖ A) *ᵥ v) =
      Set.range fun X : Matrix m n R ↦ (A * X * Bᵀ).vec := by
  rw [← vec_bijective.surjective.range_comp]
  exact congrArg Set.range (funext fun X ↦ kronecker_mulVec_vec A X B)

omit [Fintype l] [Fintype p] in
/-- For symmetric `V`, the difference `X - M` vectorizes into the range of `V ⊗ₖ U` exactly when
`X` lies in the affine set `{M + U * B * V}`. -/
theorem IsSymm.vec_sub_mem_range_kronecker_mulVec_iff [NonUnitalCommRing R] {V : Matrix n n R}
    (hV : V.IsSymm) (U : Matrix m m R) (M X : Matrix m n R) :
    (X - M).vec ∈ Set.range (fun v : n × m → R ↦ (V ⊗ₖ U) *ᵥ v) ↔
      X ∈ Set.range fun B : Matrix m n R ↦ M + U * B * V := by
  rw [range_kronecker_mulVec, hV.eq]
  simp [eq_sub_iff_add_eq', ← vec_add, vec_inj]

/-- For symmetric `V`, the Euclidean column-stacking of `X` lies in the affine subspace through
the column-stacking of `M` with direction the range of `V ⊗ₖ U` exactly when `X` lies in the
affine set `{M + U * B * V}`. -/
theorem IsSymm.toLp_vec_mem_mk'_range_toEuclideanLin_kronecker_iff {𝕜 : Type*} [RCLike 𝕜]
    [DecidableEq m] [DecidableEq n] {V : Matrix n n 𝕜} (hV : V.IsSymm) (U : Matrix m m 𝕜)
    (M X : Matrix m n 𝕜) :
    WithLp.toLp 2 X.vec ∈ AffineSubspace.mk' (WithLp.toLp 2 M.vec)
        (LinearMap.range (toEuclideanLin (V ⊗ₖ U))) ↔
      X ∈ Set.range fun B : Matrix m n 𝕜 ↦ M + U * B * V := by
  rw [← hV.vec_sub_mem_range_kronecker_mulVec_iff]
  simp only [AffineSubspace.mem_mk', vsub_eq_sub, ← WithLp.toLp_sub, ← vec_sub,
    LinearMap.mem_range, toLpLin_apply, (WithLp.toLp_injective 2).eq_iff, Set.mem_range]
  -- Both sides quantify over the same vector, once in its Euclidean copy.
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y.ofLp, hy⟩, fun ⟨y, hy⟩ ↦ ⟨WithLp.toLp 2 y, hy⟩⟩

/-- For positive semidefinite `U` and `V`, the covariance quadratic form
`trace (Tᵀ * U * T * V)` is nonnegative. It is the quadratic form of `V ⊗ₖ U` at `vec T`. -/
theorem PosSemidef.trace_transpose_mul_mul_mul_nonneg {U : Matrix m m ℝ}
    {V : Matrix n n ℝ} (hU : U.PosSemidef) (hV : V.PosSemidef) (T : Matrix m n ℝ) :
    0 ≤ (Tᵀ * U * T * V).trace := by
  simpa only [star_trivial, hV.isHermitian.isSymm.vec_dotProduct_kronecker_mulVec_vec] using
    (hV.kronecker hU).dotProduct_mulVec_nonneg T.vec

/-- For positive definite `U` and `V` and nonzero `T`, the weighted trace form
`trace (Tᴴ * U * T * V)` is positive. It is the quadratic form of `Vᵀ ⊗ₖ U` at `vec T`. -/
theorem PosDef.trace_conjTranspose_mul_mul_mul_pos {𝕜 : Type*} [RCLike 𝕜] {U : Matrix m m 𝕜}
    {V : Matrix n n 𝕜} (hU : U.PosDef) (hV : V.PosDef) {T : Matrix m n 𝕜} (hT : T ≠ 0) :
    0 < (Tᴴ * U * T * V).trace := by
  have h := (hV.transpose.kronecker hU).dotProduct_mulVec_pos (x := T.vec)
    (by rwa [Ne, vec_eq_zero_iff])
  rwa [star_vec_dotProduct_kronecker_mulVec_vec, transpose_transpose] at h

/-- Two matrices acting on column-stacked matrices agree when their sesquilinear forms agree on
all column-stacked matrices. -/
theorem eq_of_star_vec_dotProduct_mulVec_vec [NonAssocSemiring R] [StarRing R]
    {M N : Matrix (n × m) (p × l) R}
    (h : ∀ (X : Matrix m n R) (Y : Matrix l p R),
      star X.vec ⬝ᵥ M *ᵥ Y.vec = star X.vec ⬝ᵥ N *ᵥ Y.vec) :
    M = N := by
  classical
  ext x y
  simpa [Matrix.vec_single] using h (Matrix.single x.2 x.1 1) (Matrix.single y.2 y.1 1)

end Matrix
