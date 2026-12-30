/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Vectorized matrices: linear structure, Kronecker forms and ranges

Column-stacking vectorization `Matrix.vec` is a linear equivalence between `m × n` matrices and
functions on `n × m`, whose inverse puts `v (j, i)` at entry `(i, j)`.

The bilinear and sesquilinear forms of a Kronecker product `V ⊗ₖ U` on column-stacked matrices
are traces, and its range consists of the column-stacked matrices `U * X * Vᵀ`.

## Main results

* `Matrix.vecLinearEquiv`: vectorization as a linear equivalence.
* `Matrix.star_dotProduct_eq_sum_trace`: the sesquilinear dot product of two families of matrices
  is a sum of traces.
* `Matrix.kronecker_mulVec_uncurry`: the Kronecker action on matrices read in row-major order.
* `Matrix.mulVec_mulVec_apply_eq_sum_kronecker_mulVec_vec`: if `X * X' = 1`, then `A (M y)` is
  the matrix with entries `(A ⊗ₖ Xᵀ) (vec Mᵀ)` times `X' y`.
* `Matrix.vec_dotProduct_kronecker_mulVec_vec`: the trace formula for the bilinear form of
  `V ⊗ₖ U` on vectorized matrices.
* `Matrix.IsSymm.vec_dotProduct_kronecker_mulVec_vec`: the same formula for symmetric `V`,
  without the transpose.
* `Matrix.star_vec_dotProduct_kronecker_mulVec_vec`: the trace formula for the sesquilinear form
  of `V ⊗ₖ U` on vectorized matrices.
* `Matrix.vec_transpose_of_curry`: vectorizing the transpose of `Matrix.of (Function.curry ψ)`
  recovers `ψ`.
* `Matrix.star_dotProduct_kronecker_one_mulVec`, `Matrix.star_dotProduct_one_kronecker_mulVec`:
  trace formulas for `O ⊗ₖ 1` and `1 ⊗ₖ O` acting on bipartite vectors `α × β → R`.
* `Matrix.range_kronecker_mulVec`: the range of `B ⊗ₖ A` on vectorized matrices consists of the
  vectorizations of `A * X * Bᵀ`.
* `Matrix.vec_sub_mem_range_kronecker_mulVec_iff`: `vec (X - M)` lies in the range of `V ⊗ₖ U`
  exactly when `X` lies in the affine set `{M + U * B * Vᵀ}`.
* `Matrix.toLp_vec_mem_mk'_range_toLpLin_kronecker_iff`: the same in `WithLp` coordinates, for
  the affine subspace through `vec M` with direction the range of `toLpLin a b (V ⊗ₖ U)`.
* `Matrix.eq_of_star_vec_dotProduct_mulVec_vec`: a matrix acting on column-stacked matrices is
  determined by its sesquilinear form on column-stacked matrices.
* `Matrix.star_vec_one`, `Matrix.star_vec_one_dotProduct_vec_one`: the vector
  `vec 1 = ∑ i, e_i ⊗ e_i` is fixed by the involution, and its squared norm is `n`.
-/

public section

open scoped Kronecker Matrix

namespace Matrix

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

/-- The sesquilinear dot product of two families `x`, `y` of matrices, read as functions of the
index of the family and the two matrix indices, is the sum of the traces of `x_iᴴ y_i`. -/
theorem star_dotProduct_eq_sum_trace {ι m n R : Type*} [Fintype ι] [Fintype m] [Fintype n]
    [AddCommMonoid R] [Mul R] [Star R] (x y : ι × m × n → R) :
    star x ⬝ᵥ y =
      ∑ i, ((of fun j k ↦ x (i, j, k))ᴴ * of fun j k ↦ y (i, j, k)).trace := by
  simp only [dotProduct, Fintype.sum_prod_type, trace, diag_apply, Matrix.mul_apply,
    conjTranspose_apply, of_apply, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

section Kronecker

/-- The Kronecker action on matrices read in row-major order. -/
theorem kronecker_mulVec_uncurry {R i j k l : Type*} [NonUnitalCommSemiring R]
    [Fintype j] [Fintype k] (A : Matrix i j R) (X : Matrix j k R) (C : Matrix l k R) :
    (A ⊗ₖ C) *ᵥ Function.uncurry X = Function.uncurry (A * X * Cᵀ) := by
  have h := kronecker_mulVec_vec C Xᵀ A
  rw [vec_eq_uncurry, vec_eq_uncurry] at h
  -- Refold the transpose so `transpose_apply` reads both vectorizations in row-major order.
  have hT : C * Xᵀ * Aᵀ = (A * X * Cᵀ)ᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [hT] at h
  simpa only [transpose_apply] using h

/-- If `X * X' = 1`, then `M y` is read off from the Kronecker action on `vec Mᵀ`: the entry `i` of
`A (M y)` is the sum over `j` of the entry `(i, j)` of `(A ⊗ₖ Xᵀ) (vec Mᵀ)`, which is
`(A * M * X) i j`, times the entry `j` of `X' y`. -/
theorem mulVec_mulVec_apply_eq_sum_kronecker_mulVec_vec {R l m n k : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq n] (A : Matrix l m R) {X : Matrix n k R}
    {X' : Matrix k n R} (h : X * X' = 1) (M : Matrix m n R) (y : n → R) (i : l) :
    (A *ᵥ (M *ᵥ y)) i = ∑ j : k, ((A ⊗ₖ Xᵀ) *ᵥ (Mᵀ).vec) (i, j) * (X' *ᵥ y) j := by
  have hprod : A *ᵥ (M *ᵥ y) = (A * M * X) *ᵥ (X' *ᵥ y) := by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc _ X, h, Matrix.mul_one]
  rw [hprod, kronecker_mulVec_vec]
  simp [mulVec, dotProduct, vec, Matrix.mul_assoc, ← transpose_mul]

variable {R l m n p : Type*} [Fintype m] [Fintype n]

/-- The range of a Kronecker product `B ⊗ₖ A` acting on vectors indexed by `n × m` consists of the
column-stacked matrices `A * X * Bᵀ`. -/
theorem range_kronecker_mulVec [NonUnitalCommSemiring R] (A : Matrix l m R) (B : Matrix p n R) :
    Set.range (fun v : n × m → R ↦ (B ⊗ₖ A) *ᵥ v) =
      Set.range fun X : Matrix m n R ↦ (A * X * Bᵀ).vec := by
  rw [← vec_bijective.surjective.range_comp]
  exact congrArg Set.range (funext fun X ↦ kronecker_mulVec_vec A X B)

/-- The difference `X - M` vectorizes into the range of `V ⊗ₖ U` exactly when `X` lies in the
affine set `{M + U * B * Vᵀ}`. -/
theorem vec_sub_mem_range_kronecker_mulVec_iff [NonUnitalCommRing R]
    (U : Matrix l m R) (V : Matrix p n R) (M X : Matrix l p R) :
    (X - M).vec ∈ Set.range (fun v : n × m → R ↦ (V ⊗ₖ U) *ᵥ v) ↔
      X ∈ Set.range fun B : Matrix m n R ↦ M + U * B * Vᵀ := by
  rw [range_kronecker_mulVec]
  simp [eq_sub_iff_add_eq', ← vec_add, vec_inj]

/-- The `WithLp` column-stacking of `X` lies in the affine subspace through the column-stacking
of `M` with direction the range of `toLpLin a b (V ⊗ₖ U)` exactly when `X` lies in the affine set
`{M + U * B * Vᵀ}`. -/
theorem toLp_vec_mem_mk'_range_toLpLin_kronecker_iff [CommRing R] [DecidableEq m] [DecidableEq n]
    (a b : ENNReal) (U : Matrix l m R) (V : Matrix p n R) (M X : Matrix l p R) :
    WithLp.toLp b X.vec ∈ AffineSubspace.mk' (WithLp.toLp b M.vec)
        (LinearMap.range (toLpLin a b (V ⊗ₖ U))) ↔
      X ∈ Set.range fun B : Matrix m n R ↦ M + U * B * Vᵀ := by
  rw [← vec_sub_mem_range_kronecker_mulVec_iff]
  simp only [AffineSubspace.mem_mk', vsub_eq_sub, ← WithLp.toLp_sub, ← vec_sub,
    LinearMap.mem_range, toLpLin_apply, (WithLp.toLp_injective b).eq_iff, Set.mem_range]
  -- Both sides quantify over the same vector, once in its `WithLp` copy.
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y.ofLp, hy⟩, fun ⟨y, hy⟩ ↦ ⟨WithLp.toLp a y, hy⟩⟩

section Forms

variable [Fintype l] [Fintype p]

/-- The bilinear form of a Kronecker product on column-stacked matrices is a trace:
`vec A ⬝ᵥ (V ⊗ₖ U) *ᵥ vec B = trace (Aᵀ * U * B * Vᵀ)`. -/
theorem vec_dotProduct_kronecker_mulVec_vec [NonUnitalCommSemiring R]
    (A : Matrix l p R) (U : Matrix l m R) (B : Matrix m n R) (V : Matrix p n R) :
    A.vec ⬝ᵥ (V ⊗ₖ U) *ᵥ B.vec = (Aᵀ * U * B * Vᵀ).trace := by
  rw [Matrix.kronecker_mulVec_vec, Matrix.vec_dotProduct_vec]
  simp only [Matrix.mul_assoc]

/-- For symmetric `V`, the Kronecker bilinear form on column-stacked matrices is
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

/-- Vectorizing the transpose of the coefficient matrix `Matrix.of (Function.curry ψ)` recovers
the bipartite vector `ψ`. -/
theorem vec_transpose_of_curry {α β : Type*} (ψ : α × β → R) :
    (of (Function.curry ψ))ᵀ.vec = ψ := by
  ext ⟨a, b⟩
  rfl

/-- Matrix element of `O ⊗ₖ 1` on bipartite vectors as a trace against the reduced matrix
`M_φ * M_ψᴴ`. -/
theorem star_dotProduct_kronecker_one_mulVec {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [CommSemiring R] [Star R] (O : Matrix α α R) (ψ φ : α × β → R) :
    star ψ ⬝ᵥ ((O ⊗ₖ (1 : Matrix β β R)) *ᵥ φ) =
      (O * (of (Function.curry φ) * (of (Function.curry ψ))ᴴ)).trace := by
  let Mψ : Matrix α β R := of (Function.curry ψ)
  let Mφ : Matrix α β R := of (Function.curry φ)
  have h := star_vec_dotProduct_kronecker_mulVec_vec Mψᵀ (1 : Matrix β β R) Mφᵀ O
  calc star ψ ⬝ᵥ ((O ⊗ₖ (1 : Matrix β β R)) *ᵥ φ)
      = star Mψᵀ.vec ⬝ᵥ ((O ⊗ₖ (1 : Matrix β β R)) *ᵥ Mφᵀ.vec) := by
          rw [vec_transpose_of_curry, vec_transpose_of_curry]
    _ = (O * (Mφ * Mψᴴ)).trace := by
          rw [h, Matrix.mul_one, ← trace_transpose, transpose_mul, transpose_mul,
            transpose_transpose, transpose_transpose,
            conjTranspose_transpose_eq_transpose_conjTranspose, transpose_transpose]

/-- Matrix element of `1 ⊗ₖ O` on bipartite vectors as a trace against the reduced matrix
`M_ψᴴ * M_φ`. -/
theorem star_dotProduct_one_kronecker_mulVec {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [CommSemiring R] [Star R] (O : Matrix β β R) (ψ φ : α × β → R) :
    star ψ ⬝ᵥ (((1 : Matrix α α R) ⊗ₖ O) *ᵥ φ) =
      (((of (Function.curry ψ))ᴴ * of (Function.curry φ)) * Oᵀ).trace := by
  let Mψ : Matrix α β R := of (Function.curry ψ)
  let Mφ : Matrix α β R := of (Function.curry φ)
  have h := star_vec_dotProduct_kronecker_mulVec_vec Mψᵀ O Mφᵀ (1 : Matrix α α R)
  calc star ψ ⬝ᵥ (((1 : Matrix α α R) ⊗ₖ O) *ᵥ φ)
      = star Mψᵀ.vec ⬝ᵥ (((1 : Matrix α α R) ⊗ₖ O) *ᵥ Mφᵀ.vec) := by
          rw [vec_transpose_of_curry, vec_transpose_of_curry]
    _ = ((Mψᴴ * Mφ) * Oᵀ).trace := by
          rw [h, transpose_one, Matrix.mul_one, ← trace_transpose, transpose_mul, transpose_mul,
            transpose_transpose, conjTranspose_transpose_eq_transpose_conjTranspose,
            transpose_transpose, trace_mul_comm, Matrix.mul_assoc, trace_mul_comm]

/-- Two matrices acting on column-stacked matrices agree when their sesquilinear forms agree on
all column-stacked matrices. -/
theorem eq_of_star_vec_dotProduct_mulVec_vec [NonAssocSemiring R] [InvolutiveStar R]
    {M N : Matrix (n × m) (p × l) R}
    (h : ∀ (X : Matrix m n R) (Y : Matrix l p R),
      star X.vec ⬝ᵥ M *ᵥ Y.vec = star X.vec ⬝ᵥ N *ᵥ Y.vec) :
    M = N := by
  classical
  ext x y
  obtain ⟨X, hX⟩ := vec_bijective.surjective (star (Pi.single x (1 : R)))
  simpa [hX, Matrix.vec_single] using h X (Matrix.single y.2 y.1 1)

end Forms

end Kronecker

section One

variable {n R : Type*} [DecidableEq n] [NonAssocSemiring R] [StarRing R]

/-- The vector `vec 1 = ∑ i, e_i ⊗ e_i` is fixed by the involution. -/
@[simp]
theorem star_vec_one : star (1 : Matrix n n R).vec = (1 : Matrix n n R).vec := by
  rw [star_vec, Matrix.map_one _ (star_zero R) (star_one R)]

/-- The sesquilinear square `star (vec 1) ⬝ᵥ vec 1` of `vec 1 = ∑ i, e_i ⊗ e_i` is `n`. -/
theorem star_vec_one_dotProduct_vec_one [Fintype n] :
    star (1 : Matrix n n R).vec ⬝ᵥ (1 : Matrix n n R).vec = Fintype.card n := by
  rw [star_vec_dotProduct_vec, conjTranspose_one, Matrix.mul_one, trace_one]

end One

end Matrix
