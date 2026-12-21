/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Vec
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL

/-!
# Vectorized matrices: linear structure and Kronecker quadratic forms

Column-stacking vectorization `Matrix.vec` is a linear equivalence between `m × n` matrices and
functions on `n × m`, whose inverse puts `v (j, i)` at entry `(i, j)`.

The bilinear and sesquilinear forms of a Kronecker product `V ⊗ₖ U` on column-stacked matrices
are traces, and its range consists of the column-stacked matrices `U * X * Vᵀ`.
Over a star-ordered field, for positive semidefinite `U` and `V`, `trace (Tᴴ * U * T * V)` is
nonnegative (and `trace (Tᵀ * U * T * V)` is nonnegative when the star is trivial), and for
positive definite `U` and `V` and nonzero `T`, `trace (Tᴴ * U * T * V)` is positive.

## Main results

* `Matrix.vecLinearEquiv`: vectorization as a linear equivalence.
* `Matrix.kronecker_mulVec_uncurry`: the Kronecker action on matrices read in row-major order.
* `Matrix.vec_dotProduct_kronecker_mulVec_vec`: the trace formula for the bilinear form of
  `V ⊗ₖ U` on vectorized matrices.
* `Matrix.IsSymm.vec_dotProduct_kronecker_mulVec_vec`: the same formula for symmetric `V`,
  without the transpose.
* `Matrix.star_vec_dotProduct_kronecker_mulVec_vec`: the trace formula for the sesquilinear form
  of `V ⊗ₖ U` on vectorized matrices.
* `Matrix.range_kronecker_mulVec`: the range of `B ⊗ₖ A` on vectorized matrices consists of the
  vectorizations of `A * X * Bᵀ`.
* `Matrix.vec_sub_mem_range_kronecker_mulVec_iff`: `vec (X - M)` lies in the range of `V ⊗ₖ U`
  exactly when `X` lies in the affine set `{M + U * B * Vᵀ}`.
* `Matrix.toLp_vec_mem_mk'_range_toLpLin_kronecker_iff`: the same in `WithLp` coordinates, for
  the affine subspace through `vec M` with direction the range of `toLpLin a b (V ⊗ₖ U)`.
* `Matrix.PosSemidef.trace_conjTranspose_mul_mul_mul_nonneg`: nonnegativity of
  `trace (Tᴴ * U * T * V)` for positive semidefinite `U` and `V` over a star-ordered field.
* `Matrix.PosSemidef.trace_transpose_mul_mul_mul_nonneg`: nonnegativity of
  `trace (Tᵀ * U * T * V)` for positive semidefinite `U` and `V` over a star-ordered field with
  trivial star.
* `Matrix.PosDef.trace_conjTranspose_mul_mul_mul_pos`: positivity of `trace (Tᴴ * U * T * V)` for
  positive definite `U` and `V` and nonzero `T` over a star-ordered field.
* `Matrix.eq_of_star_vec_dotProduct_mulVec_vec`: a matrix acting on column-stacked matrices is
  determined by its sesquilinear form on column-stacked matrices.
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

section PosSemidef

variable {K m n : Type*} [Fintype m] [Fintype n]

/-- Expanding the weighted trace form `trace (Tᴴ * U * T * V)` for `LDLᴴ`-factored matrices
`U = L₁ * diagonal d₁ * L₁ᴴ` and `V = L₂ * diagonal d₂ * L₂ᴴ`. -/
private theorem trace_conjTranspose_mul_ldl_mul_ldl [NonUnitalCommSemiring K] [StarRing K]
    [DecidableEq m] [DecidableEq n] (T : Matrix m n K) (L₁ : Matrix m m K) (d₁ : m → K)
    (L₂ : Matrix n n K) (d₂ : n → K) :
    (Tᴴ * (L₁ * diagonal d₁ * L₁ᴴ) * T * (L₂ * diagonal d₂ * L₂ᴴ)).trace =
      ∑ j, ∑ i, d₂ j * (d₁ i * (star ((L₁ᴴ * T * L₂) i j) * (L₁ᴴ * T * L₂) i j)) := by
  have hcyc :
      (Tᴴ * (L₁ * diagonal d₁ * L₁ᴴ) * T * (L₂ * diagonal d₂ * L₂ᴴ)).trace =
        ((L₁ᴴ * T * L₂)ᴴ * diagonal d₁ * (L₁ᴴ * T * L₂) * diagonal d₂).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm _ L₂ᴴ]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hcyc]
  set S := L₁ᴴ * T * L₂
  simp only [trace, diag_apply, Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ac_rfl

variable [Field K] [PartialOrder K] [StarRing K] [StarOrderedRing K]

/-- For positive semidefinite `U` and `V` over a star-ordered field, the weighted trace form
`trace (Tᴴ * U * T * V)` is nonnegative. -/
theorem PosSemidef.trace_conjTranspose_mul_mul_mul_nonneg {U : Matrix m m K}
    {V : Matrix n n K} (hU : U.PosSemidef) (hV : V.PosSemidef) (T : Matrix m n K) :
    0 ≤ (Tᴴ * U * T * V).trace := by
  classical
  let _ : LinearOrder m := LinearOrder.lift' (Fintype.equivFin m) (Fintype.equivFin m).injective
  let _ : LinearOrder n := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  obtain ⟨L₁, d₁, -, -, hd₁, hUeq⟩ := hU.exists_LDL
  obtain ⟨L₂, d₂, -, -, hd₂, hVeq⟩ := hV.exists_LDL
  rw [hUeq, hVeq, trace_conjTranspose_mul_ldl_mul_ldl]
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hd₂ j) (mul_nonneg (hd₁ i) (star_mul_self_nonneg _))

/-- For positive semidefinite `U` and `V` over a star-ordered field with trivial star (such as
`ℚ` or `ℝ`), the trace form `trace (Tᵀ * U * T * V)` is nonnegative. -/
theorem PosSemidef.trace_transpose_mul_mul_mul_nonneg [TrivialStar K] {U : Matrix m m K}
    {V : Matrix n n K} (hU : U.PosSemidef) (hV : V.PosSemidef) (T : Matrix m n K) :
    0 ≤ (Tᵀ * U * T * V).trace := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hU.trace_conjTranspose_mul_mul_mul_nonneg hV T

/-- For positive definite `U` and `V` over a star-ordered field and nonzero `T`, the weighted
trace form `trace (Tᴴ * U * T * V)` is positive. -/
theorem PosDef.trace_conjTranspose_mul_mul_mul_pos {U : Matrix m m K}
    {V : Matrix n n K} (hU : U.PosDef) (hV : V.PosDef) {T : Matrix m n K} (hT : T ≠ 0) :
    0 < (Tᴴ * U * T * V).trace := by
  classical
  let _ : LinearOrder m := LinearOrder.lift' (Fintype.equivFin m) (Fintype.equivFin m).injective
  let _ : LinearOrder n := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  obtain ⟨L₁, d₁, hL₁, hL₁1, hd₁, hUeq⟩ := hU.posSemidef.exists_LDL
  obtain ⟨L₂, d₂, hL₂, hL₂1, hd₂, hVeq⟩ := hV.posSemidef.exists_LDL
  have hdetL₁ : L₁.det = 1 := by
    rw [det_of_isLowerTriangular _ hL₁, Finset.prod_eq_one fun i _ ↦ hL₁1 i]
  have hdetL₂ : L₂.det = 1 := by
    rw [det_of_isLowerTriangular _ hL₂, Finset.prod_eq_one fun i _ ↦ hL₂1 i]
  have hne₁ (i : m) : d₁ i ≠ 0 := by
    have hdetU := (isUnit_iff_isUnit_det U).mp hU.isUnit
    rw [hUeq, det_mul, det_mul, det_diagonal, det_conjTranspose, hdetL₁, star_one, one_mul,
      mul_one] at hdetU
    exact Finset.prod_ne_zero_iff.mp hdetU.ne_zero i (Finset.mem_univ i)
  have hne₂ (j : n) : d₂ j ≠ 0 := by
    have hdetV := (isUnit_iff_isUnit_det V).mp hV.isUnit
    rw [hVeq, det_mul, det_mul, det_diagonal, det_conjTranspose, hdetL₂, star_one, one_mul,
      mul_one] at hdetV
    exact Finset.prod_ne_zero_iff.mp hdetV.ne_zero j (Finset.mem_univ j)
  have hS : L₁ᴴ * T * L₂ ≠ 0 := fun h0 ↦ hT <| by
    have h1 := congrArg (fun M ↦ L₁ᴴ⁻¹ * M * L₂⁻¹) h0
    have hu₁ : IsUnit L₁ᴴ.det := by rw [det_conjTranspose, hdetL₁, star_one]; exact isUnit_one
    have hu₂ : IsUnit L₂.det := hdetL₂ ▸ isUnit_one
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc,
      nonsing_inv_mul_cancel_left _ _ hu₁] at h1
    rwa [← Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hu₂] at h1
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j, (L₁ᴴ * T * L₂) i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hS (Matrix.ext h)
  rw [hUeq, hVeq, trace_conjTranspose_mul_ldl_mul_ldl]
  refine Finset.sum_pos' (fun j _ ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hd₂ j) (mul_nonneg (hd₁ i) (star_mul_self_nonneg _)))
    ⟨j₀, Finset.mem_univ j₀, Finset.sum_pos' (fun i _ ↦
      mul_nonneg (hd₂ j₀) (mul_nonneg (hd₁ i) (star_mul_self_nonneg _)))
      ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne
        (mul_nonneg (hd₂ j₀) (mul_nonneg (hd₁ i₀) (star_mul_self_nonneg _)))
        (Ne.symm (mul_ne_zero (hne₂ j₀) (mul_ne_zero (hne₁ i₀)
          (mul_ne_zero (star_ne_zero.mpr hij₀) hij₀))))⟩⟩

end PosSemidef

end Matrix
