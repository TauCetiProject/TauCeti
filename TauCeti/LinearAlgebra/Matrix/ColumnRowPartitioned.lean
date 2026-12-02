/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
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
`Matrix.fromRows_add`), as for `Matrix.fromBlocks_add`.

It also identifies the row-partitioned matrix `(0; 1)`, reindexed along an equivalence
`e : ι ≃ n₁ ⊕ n₂`, with the frame of the standard basis columns `e⁻¹ (inr j)` of `ι`.

Over a field, `A.mulVec` is surjective exactly when the rows of `A` are linearly independent
(`Matrix.mulVec_surjective_iff_linearIndependent_row`). Stacking one more row `r` under a matrix
`A` of full row rank therefore keeps the row rank full exactly when `r` is not a combination
`c ᵥ* A` of the rows of `A`. For a Jacobian matrix this is the transversality test for a
hyperplane section: the hyperplane `ℓ = 0` is transverse to the zero set exactly where `ℓ` is not
a combination of the gradients of the equations.

Along a splitting `σ : b ⊕ c ≃ n` of an index type, a matrix is determined by its two column
blocks, or its two row blocks, and the blocks of `h * (A B)` and of `(A; B) * h`, with the columns,
respectively rows, of the partitioned matrix reindexed along `σ`, are `h * A`, `h * B`, `A * h`
and `B * h`.

## Main declarations

* `Matrix.linearIndependent_row_fromCols_of_left`,
  `Matrix.linearIndependent_row_fromCols_of_right`: the rows of `[A | B]` are linearly
  independent when those of `A`, respectively `B`, are.
* `Matrix.linearIndependent_row_one_fromCols`: the rows of `[I | A]` are linearly independent.
* `Matrix.linearIndependent_row_fromCols_one`: the rows of `[B | I]` are linearly
  independent.
* `Matrix.fromCols_add` and `Matrix.fromRows_add`: sums of partitioned matrices are blockwise.
* `Matrix.fromRows_zero_one_submatrix_equiv`: reindexed along `e : ι ≃ n₁ ⊕ n₂`, the matrix
  `(0; 1)` is the frame of the standard basis columns `e⁻¹ (inr j)`.
* `Matrix.eq_mulVec_mulVec_of_mulVec_eq_zero`: if `P` has a right inverse and `F` a left inverse
  `L` with `P F = 0`, of complementary sizes, then every `u` with `P u = 0` is `F (L u)`.
* `Matrix.mulVec_surjective_fromRows_replicateRow_iff`: if `A` has full row rank, the matrix
  `(A; r)` has full row rank exactly when `r` is not of the form `c ᵥ* A`.
* `Matrix.ext_of_submatrix_id_comp_inl_inr`, `Matrix.ext_of_submatrix_comp_inl_inr_id`: a matrix
  is determined by its column blocks, respectively row blocks, along a splitting `σ`.
* `Matrix.submatrix_mul_fromCols_submatrix_comp_inl`,
  `Matrix.submatrix_fromRows_submatrix_mul_comp_inl` and their `inr` companions: the blocks of
  `h * (A B)` and `(A; B) * h` along `σ`.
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

section Splitting

/-! ### Blocks along a splitting `σ : b ⊕ c ≃ n` of an index type -/

variable {R l m n b c : Type*}

/-- A matrix with columns indexed by `n` is determined by its two column blocks along a splitting
`σ : b ⊕ c ≃ n`. -/
theorem ext_of_submatrix_id_comp_inl_inr (σ : b ⊕ c ≃ n) {X Y : Matrix m n R}
    (h₁ : X.submatrix id (σ ∘ Sum.inl) = Y.submatrix id (σ ∘ Sum.inl))
    (h₂ : X.submatrix id (σ ∘ Sum.inr) = Y.submatrix id (σ ∘ Sum.inr)) : X = Y := by
  ext i j
  obtain ⟨j, rfl⟩ := σ.surjective j
  rcases j with j | j
  · simpa using congrArg (fun M : Matrix m b R ↦ M i j) h₁
  · simpa using congrArg (fun M : Matrix m c R ↦ M i j) h₂

/-- A matrix with rows indexed by `n` is determined by its two row blocks along a splitting
`σ : b ⊕ c ≃ n`. -/
theorem ext_of_submatrix_comp_inl_inr_id (σ : b ⊕ c ≃ n) {X Y : Matrix n m R}
    (h₁ : X.submatrix (σ ∘ Sum.inl) id = Y.submatrix (σ ∘ Sum.inl) id)
    (h₂ : X.submatrix (σ ∘ Sum.inr) id = Y.submatrix (σ ∘ Sum.inr) id) : X = Y := by
  ext i j
  obtain ⟨i, rfl⟩ := σ.surjective i
  rcases i with i | i
  · simpa using congrArg (fun M : Matrix b m R ↦ M i j) h₁
  · simpa using congrArg (fun M : Matrix c m R ↦ M i j) h₂

variable [NonUnitalNonAssocSemiring R] (σ : b ⊕ c ≃ n)

/-- The column block `σ ∘ Sum.inl` of `h * (A B)`, with the columns of `(A B)` reindexed along
`σ : b ⊕ c ≃ n`, is `h * A`. -/
@[simp]
theorem submatrix_mul_fromCols_submatrix_comp_inl [Fintype m] (h : Matrix l m R)
    (A : Matrix m b R) (B : Matrix m c R) :
    (h * (fromCols A B).submatrix id σ.symm).submatrix id (σ ∘ Sum.inl) = h * A := by
  ext i j
  simp [Matrix.mul_apply]

/-- The column block `σ ∘ Sum.inr` of `h * (A B)`, with the columns of `(A B)` reindexed along
`σ : b ⊕ c ≃ n`, is `h * B`. -/
@[simp]
theorem submatrix_mul_fromCols_submatrix_comp_inr [Fintype m] (h : Matrix l m R)
    (A : Matrix m b R) (B : Matrix m c R) :
    (h * (fromCols A B).submatrix id σ.symm).submatrix id (σ ∘ Sum.inr) = h * B := by
  ext i j
  simp [Matrix.mul_apply]

/-- The row block `σ ∘ Sum.inl` of `(A; B) * h`, with the rows of `(A; B)` reindexed along
`σ : b ⊕ c ≃ n`, is `A * h`. -/
@[simp]
theorem submatrix_fromRows_submatrix_mul_comp_inl [Fintype m] (A : Matrix b m R)
    (B : Matrix c m R) (h : Matrix m l R) :
    ((fromRows A B).submatrix σ.symm id * h).submatrix (σ ∘ Sum.inl) id = A * h := by
  ext i j
  simp [Matrix.mul_apply]

/-- The row block `σ ∘ Sum.inr` of `(A; B) * h`, with the rows of `(A; B)` reindexed along
`σ : b ⊕ c ≃ n`, is `B * h`. -/
@[simp]
theorem submatrix_fromRows_submatrix_mul_comp_inr [Fintype m] (A : Matrix b m R)
    (B : Matrix c m R) (h : Matrix m l R) :
    ((fromRows A B).submatrix σ.symm id * h).submatrix (σ ∘ Sum.inr) id = B * h := by
  ext i j
  simp [Matrix.mul_apply]

end Splitting

end Matrix
