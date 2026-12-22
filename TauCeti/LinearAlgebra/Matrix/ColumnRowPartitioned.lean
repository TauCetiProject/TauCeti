/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Linear independence of rows in partitioned matrices, and standard frames

This file proves that the rows of a column-partitioned matrix `[A | B]` are linearly independent
as soon as the rows of one of its blocks are: two distinct combinations of the rows already
differ on the columns of that block, so no nontrivial combination of the rows vanishes.

The main instance is a block that is an identity matrix, whose rows are linearly independent by
`Matrix.linearIndependent_row_one`. Consequently a matrix in systematic form has full row rank,
which is what turns a row count into a dimension: over a field, `[I | A]` has as many rows as the
dimension of the code it generates, and `[B | I]` has as many rows as the codimension of the code
it checks.

Sums of partitioned matrices are computed blockwise (`Matrix.fromCols_add`,
`Matrix.fromRows_add`), as for `Matrix.fromBlocks_add`, and so is the matrix `Aᵀ N A` for
`A = fromCols X Y` (`Matrix.transpose_fromCols_mul_mul_fromCols`).

It also identifies the row-partitioned matrix `(0; 1)`, reindexed along an equivalence
`e : ι ≃ n₁ ⊕ n₂`, with the frame of the standard basis columns `e⁻¹ (inr j)` of `ι`.

Over a field, `A.mulVec` is surjective exactly when the rows of `A` are linearly independent
(`Matrix.mulVec_surjective_iff_linearIndependent_row`). Stacking one more row `r` under a matrix
`A` of full row rank therefore keeps the row rank full exactly when `r` is not a combination
`c ᵥ* A` of the rows of `A`. For a Jacobian matrix this is the transversality test for a
hyperplane section: the hyperplane `ℓ = 0` is transverse to the zero set exactly where `ℓ` is not
a combination of the gradients of the equations.

## Main declarations

* `Matrix.linearIndependent_row_fromCols_of_left`,
  `Matrix.linearIndependent_row_fromCols_of_right`: the rows of `[A | B]` are linearly
  independent when those of `A`, respectively `B`, are.
* `Matrix.linearIndependent_row_one_fromCols`: the rows of `[I | A]` are linearly independent.
* `Matrix.linearIndependent_row_fromCols_one`: the rows of `[B | I]` are linearly
  independent.
* `Matrix.fromCols_add` and `Matrix.fromRows_add`: sums of partitioned matrices are blockwise.
* `Matrix.transpose_fromCols_mul_mul_fromCols`: the matrix `Aᵀ N A` for `A = fromCols X Y`, in
  blocks.
* `Matrix.conjTranspose_mul_self_fromRows_add_eq`, `Matrix.conjTranspose_mul_self_fromRows_add`:
  replacing pairs of rows by their sums adds the cross term to the Gram matrix.
* `Matrix.range_mulVecLin_fromCols`: the column span of `fromCols x y` is the supremum of the
  column spans of `x` and `y`.
* `Matrix.fromRows_zero_one_submatrix_equiv`: reindexed along `e : ι ≃ n₁ ⊕ n₂`, the matrix
  `(0; 1)` is the frame of the standard basis columns `e⁻¹ (inr j)`.
* `Matrix.eq_mulVec_mulVec_of_mulVec_eq_zero`: if `P` has a right inverse and `F` a left inverse
  `L` with `P F = 0`, of complementary sizes, then every `u` with `P u = 0` is `F (L u)`.
* `Matrix.exists_mul_eq_one_of_isUnit_det_mul_fromCols_add_fromBlocks`: `F` has a left inverse if
  a Gram matrix of `(F | p)` with an added block has a unit determinant.
* `Matrix.mulVec_surjective_fromRows_replicateRow_iff`: if `A` has full row rank, the matrix
  `(A; r)` has full row rank exactly when `r` is not of the form `c ᵥ* A`.
* `TauCeti.standardFrameMatrix`: the matrix whose row `k` is the standard basis vector at `i k`, for
  example `(1 0)`.
* `TauCeti.det_fromRows_standardFrameMatrix`: the determinant of the standard frame stacked over `Y`
  is a minor of `Y`.

## Attribution

`TauCeti.standardFrameMatrix` and `TauCeti.det_fromRows_standardFrameMatrix` are adapted from
`New.Rows.standardFrame` and `New.Rows.stackedDet_standardFrame` in
`grh/src/New/Determinant/Exchange/ExplicitMatching.lean` of
[grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Matrix

/-- The row indexed by `Sum.inr j` in `A.fromRows (a • 1)` is the scaled standard basis vector. -/
@[simp]
theorem row_fromRows_smul_one_inr {R r k : Type*} [MulZeroOneClass R] [DecidableEq k]
    (A : Matrix r k R) (a : R) (j : k) :
    (A.fromRows (a • (1 : Matrix k k R))).row (.inr j) = a • Pi.single j (1 : R) := by
  ext i
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

section Add

variable {R m m₁ m₂ n n₁ n₂ : Type*} [Add R]

@[simp]
theorem fromCols_add (A₁ B₁ : Matrix m n₁ R) (A₂ B₂ : Matrix m n₂ R) :
    fromCols A₁ A₂ + fromCols B₁ B₂ = fromCols (A₁ + B₁) (A₂ + B₂) := by
  ext i (j | j) <;> rfl

@[simp]
theorem fromRows_add (A₁ B₁ : Matrix m₁ n R) (A₂ B₂ : Matrix m₂ n R) :
    fromRows A₁ A₂ + fromRows B₁ B₂ = fromRows (A₁ + B₁) (A₂ + B₂) := by
  ext (i | i) j <;> rfl

end Add

/-- The matrix `Aᵀ N A` for `A = fromCols X Y`, in blocks. -/
theorem transpose_fromCols_mul_mul_fromCols {m n₁ n₂ R : Type*} [Fintype m] [Semiring R]
    (X : Matrix m n₁ R) (Y : Matrix m n₂ R) (N : Matrix m m R) :
    (fromCols X Y)ᵀ * N * fromCols X Y =
      fromBlocks (Xᵀ * N * X) (Xᵀ * N * Y) (Yᵀ * N * X) (Yᵀ * N * Y) := by
  rw [transpose_fromCols, fromRows_mul, fromRows_mul_fromCols]

/-- **Replacing pairs of rows by their sums.** The Gram matrix of the matrix with rows `U + W`
and `V` is the Gram matrix of the matrix with rows `U`, `W` and `V` plus the cross term
`Uᴴ W + Wᴴ U`. -/
theorem conjTranspose_mul_self_fromRows_add_eq {R ι κ m : Type*} [Semiring R] [StarRing R]
    [Fintype ι] [Fintype κ] (U W : Matrix ι m R) (V : Matrix κ m R) :
    (fromRows (U + W) V)ᴴ * fromRows (U + W) V =
      (fromRows (fromRows U W) V)ᴴ * fromRows (fromRows U W) V + (Uᴴ * W + Wᴴ * U) := by
  simp only [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
    conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
  abel

/-- If the Gram matrix of the matrix with rows `U`, `W` and `V` is `M • 1`, and the cross term
`Uᴴ W + Wᴴ U` is `c • 1`, then the matrix with rows `U + W` and `V` has Gram matrix
`(M + c) • 1`. For the embeddings of a family of vectors this is the replacement of pairs of
members of a tight frame by their sums. -/
theorem conjTranspose_mul_self_fromRows_add {R ι κ m : Type*} [Semiring R] [StarRing R]
    [Fintype ι] [Fintype κ] [DecidableEq m] (U W : Matrix ι m R) (V : Matrix κ m R) {M c : R}
    (hframe : (fromRows (fromRows U W) V)ᴴ * fromRows (fromRows U W) V = M • 1)
    (hcross : Uᴴ * W + Wᴴ * U = c • 1) :
    (fromRows (U + W) V)ᴴ * fromRows (U + W) V = (M + c) • 1 := by
  rw [conjTranspose_mul_self_fromRows_add_eq, hframe, hcross, add_smul]

/-- The column span of `fromCols x y` is the supremum of the column spans of `x` and `y`. -/
@[simp]
theorem range_mulVecLin_fromCols {R P σ τ : Type*} [CommSemiring R] [Fintype σ] [Fintype τ]
    (x : Matrix P σ R) (y : Matrix P τ R) :
    LinearMap.range (fromCols x y).mulVecLin =
      LinearMap.range x.mulVecLin ⊔ LinearMap.range y.mulVecLin := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨c, rfl⟩
    rw [mulVecLin_apply, fromCols_mulVec]
    exact Submodule.add_mem_sup ⟨c ∘ Sum.inl, rfl⟩ ⟨c ∘ Sum.inr, rfl⟩
  · rintro _ ⟨r, rfl⟩
    refine ⟨Sum.elim r 0, ?_⟩
    rw [mulVecLin_apply, fromCols_mulVec_sumElim, mulVec_zero, add_zero, mulVecLin_apply]
  · rintro _ ⟨t, rfl⟩
    refine ⟨Sum.elim 0 t, ?_⟩
    rw [mulVecLin_apply, fromCols_mulVec_sumElim, mulVec_zero, zero_add, mulVecLin_apply]

variable {R m n₁ n₂ : Type*} [Semiring R]

/-- If the rows of the left block `A` are linearly independent, so are the rows of `[A | B]`. -/
theorem linearIndependent_row_fromCols_of_left {A : Matrix m n₁ R}
    (hA : LinearIndependent R A.row) (B : Matrix m n₂ R) :
    LinearIndependent R (fromCols A B).row :=
  .of_comp (LinearMap.funLeft R R Sum.inl) <| by convert hA using 1; ext; simp

/-- If the rows of the right block `B` are linearly independent, so are the rows of `[A | B]`. -/
theorem linearIndependent_row_fromCols_of_right {B : Matrix m n₂ R}
    (hB : LinearIndependent R B.row) (A : Matrix m n₁ R) :
    LinearIndependent R (fromCols A B).row :=
  .of_comp (LinearMap.funLeft R R Sum.inr) <| by convert hB using 1; ext; simp

/-- The rows of a systematic matrix `[I | A]` are linearly independent. -/
theorem linearIndependent_row_one_fromCols [DecidableEq m] (A : Matrix m n₂ R) :
    LinearIndependent R (fromCols (1 : Matrix m m R) A).row :=
  linearIndependent_row_fromCols_of_left linearIndependent_row_one A

/-- The rows of a systematic matrix `[B | I]` are linearly independent. -/
theorem linearIndependent_row_fromCols_one [DecidableEq m] (B : Matrix m n₁ R) :
    LinearIndependent R (fromCols B (1 : Matrix m m R)).row :=
  linearIndependent_row_fromCols_of_right linearIndependent_row_one B

/-- Reindexed along an equivalence `e : ι ≃ n₁ ⊕ n₂`, the matrix `(0; 1)` is the frame of the
standard basis columns `e⁻¹ (inr j)`, `j : n₂`. -/
theorem fromRows_zero_one_submatrix_equiv {R ι n₁ n₂ : Type*} [Zero R] [One R] [DecidableEq ι]
    [DecidableEq n₂] (e : ι ≃ n₁ ⊕ n₂) :
    (fromRows (0 : Matrix n₁ n₂ R) (1 : Matrix n₂ n₂ R)).submatrix e id =
      (1 : Matrix ι ι R).submatrix id (e.symm ∘ Sum.inr) := by
  ext i j
  obtain ⟨i, rfl⟩ := e.symm.surjective i
  rcases i with i | i <;> simp [Matrix.one_apply, Function.comp_def, id_eq]

/-- **The kernel of a split frame.** Let `P : β × ν` have a right inverse `B`, and let `F : ν × α`
have a left inverse `L` with `P F = 0`, where `e : β ⊕ α ≃ ν`. Then every `u` with `P u = 0` is
`F (L u)`: the square matrix stacking `P` over `L` has the inverse `(B - F L B | F)`. -/
theorem eq_mulVec_mulVec_of_mulVec_eq_zero {A ν β α : Type*} [Ring A] [IsStablyFiniteRing A]
    [Fintype ν] [DecidableEq β] [Fintype α] [DecidableEq α] {P : Matrix β ν A} {B : Matrix ν β A}
    {F : Matrix ν α A} {L : Matrix α ν A} (e : β ⊕ α ≃ ν) (hPB : P * B = 1) (hLF : L * F = 1)
    (hPF : P * F = 0) {u : ν → A} (hu : P *ᵥ u = 0) : u = F *ᵥ (L *ᵥ u) := by
  classical
  have : Finite β := Finite.of_injective _ (e.injective.comp Sum.inl_injective)
  cases nonempty_fintype β
  have h₁ : P * (B - F * L * B) = 1 := by simp [Matrix.mul_sub, ← Matrix.mul_assoc, hPF, hPB]
  have h₂ : L * (B - F * L * B) = 0 := by simp [Matrix.mul_sub, ← Matrix.mul_assoc, hLF]
  have h : fromRows P L * fromCols (B - F * L * B) F = 1 := by
    rw [fromRows_mul_fromCols, h₁, hPF, h₂, hLF, fromBlocks_one]
  -- the square matrices are inverse on both sides
  have h' := (mul_eq_one_comm_of_equiv e).1 h
  rw [fromCols_mul_fromRows] at h'
  calc u
    _ = ((B - F * L * B) * P + F * L) *ᵥ u := by rw [h', one_mulVec]
    _ = F *ᵥ (L *ᵥ u) := by simp [add_mulVec, ← mulVec_mulVec, hu]

/-- **A left inverse of a frame from a Gram determinant with an added block.** If the matrix
`R (F | p) + (0 b; 0 d)`, which changes only the columns of `p`, has a unit determinant, then `F`
has a left inverse. In particular this holds for the Gram matrix `(F | p)ᴴ J (F | p)` with `d`
added on the diagonal of the block of `p`. -/
theorem exists_mul_eq_one_of_isUnit_det_mul_fromCols_add_fromBlocks {A ν α ρ : Type*} [CommRing A]
    [Fintype ν] [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] {F : Matrix ν α A}
    {p : Matrix ν ρ A} {R : Matrix (α ⊕ ρ) ν A} {b : Matrix α ρ A} {d : Matrix ρ ρ A}
    (h : IsUnit (det (R * fromCols F p + fromBlocks 0 b 0 d))) :
    ∃ L : Matrix α ν A, L * F = 1 := by
  set N := R * fromCols F p + fromBlocks 0 b 0 d
  -- the columns `α` of `N` are `R F`, so the block `α × α` of `N⁻¹ N = 1` is `N⁻¹_{α, ·} R F`
  have hN : N.submatrix id Sum.inl = R * F := by
    ext i j
    rcases i with i | i <;> simp [N, Matrix.mul_apply]
  refine ⟨N⁻¹.submatrix Sum.inl id * R, ?_⟩
  rw [Matrix.mul_assoc, ← hN, ← submatrix_mul _ _ _ _ _ Function.bijective_id, nonsing_inv_mul N h,
    submatrix_one _ Sum.inl_injective]

section Field

variable {K m n : Type*} [Field K] [Fintype n]

/-- Stacking a row `r` under a matrix `A` whose `mulVec` is surjective keeps `mulVec` surjective
exactly when `r` is not a linear combination `c ᵥ* A` of the rows of `A`. -/
theorem mulVec_surjective_fromRows_replicateRow_iff [Fintype m] {A : Matrix m n K}
    (hA : A.mulVec.Surjective) (r : n → K) :
    (A.fromRows (replicateRow Unit r)).mulVec.Surjective ↔ r ∉ Set.range (· ᵥ* A) := by
  rw [mulVec_surjective_iff_linearIndependent_row] at hA ⊢
  have hrow : (A.fromRows (replicateRow Unit r)).row = Sum.elim A.row fun _ ↦ r := by
    ext (i | i) j <;> simp
  rw [hrow, linearIndependent_sum]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Set.range_const, hA, true_and,
    linearIndependent_unique_iff (v := fun _ : Unit ↦ r)]
  have hspan : (Set.range fun c : m → K ↦ c ᵥ* A) = Submodule.span K (Set.range A.row) := by
    rw [← range_vecMulLinear, LinearMap.coe_range, coe_vecMulLinear]
  rw [hspan, SetLike.mem_coe, Submodule.disjoint_span_singleton]
  exact ⟨fun ⟨hr, h⟩ hmem ↦ hr (h hmem), fun h ↦ ⟨fun hr ↦ h (hr ▸ zero_mem _),
    fun hmem ↦ (h hmem).elim⟩⟩

end Field

end Matrix

namespace TauCeti

variable {R p L : Type*} [DecidableEq L] [Zero R] [One R]

/-- The standard frame for a map `i : p → L`: the `p × L` matrix whose row `k` is the standard basis
vector at `i k`. For `i` the left half of a splitting `p ⊕ N ≃ L`, it is the frame `(1 0)`. -/
def standardFrameMatrix (i : p → L) : Matrix p L R :=
  (1 : Matrix L L R).submatrix i id

/-- Unfolding lemma for `TauCeti.standardFrameMatrix`. -/
theorem standardFrameMatrix_def (i : p → L) :
    (standardFrameMatrix i : Matrix p L R) = (1 : Matrix L L R).submatrix i id :=
  (rfl)

/-- The entry `(k, c)` of the standard frame is `1` if `c = i k` and `0` otherwise. -/
@[simp]
theorem standardFrameMatrix_apply (i : p → L) (k : p) (c : L) :
    (standardFrameMatrix i : Matrix p L R) k c = if i k = c then 1 else 0 :=
  Matrix.one_apply

/-- A map that preserves `0` and `1`, such as a ring homomorphism, sends the standard frame to the
standard frame. -/
@[simp]
theorem map_standardFrameMatrix {S F : Type*} [Zero S] [One S] [FunLike F R S] [ZeroHomClass F R S]
    [OneHomClass F R S] (f : F) (i : p → L) :
    (standardFrameMatrix i : Matrix p L R).map f = standardFrameMatrix i := by
  ext k c
  simp [apply_ite f]

/-- Multiplying by the standard frame on the left selects the rows `i k`. -/
@[simp]
theorem standardFrameMatrix_mul {S q : Type*} [NonAssocSemiring S] [Fintype L] (i : p → L)
    (M : Matrix L q S) : standardFrameMatrix i * M = M.submatrix i id := by
  ext k c
  simp [Matrix.mul_apply]

/-- The determinant of the standard frame stacked over `Y`, with the columns ordered by `e`, is the
minor of `Y` in the columns `e ∘ inr`: in this order the frame is `(1 0)`. -/
theorem det_fromRows_standardFrameMatrix {S N : Type*} [CommRing S] [Fintype p] [DecidableEq p]
    [Fintype N] [DecidableEq N] (e : p ⊕ N ↪ L) (Y : Matrix N L S) :
    (((standardFrameMatrix (e ∘ Sum.inl)).fromRows Y).submatrix id e).det =
      (Y.submatrix id (e ∘ Sum.inr)).det := by
  have h : ((standardFrameMatrix (e ∘ Sum.inl)).fromRows Y).submatrix id e =
      Matrix.fromBlocks 1 0 (Y.submatrix id (e ∘ Sum.inl)) (Y.submatrix id (e ∘ Sum.inr)) := by
    ext (i | i) (k | k) <;> simp [Matrix.one_apply]
  rw [h, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

end TauCeti
