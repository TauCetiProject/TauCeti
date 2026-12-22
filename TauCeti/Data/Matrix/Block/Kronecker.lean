/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Data.Matrix.Block

/-!
# Block diagonal matrices of Kronecker products

The entries of a product with a block diagonal matrix whose blocks are `1 ⊗ M i` or `M i ⊗ 1` are
sums over the index of `M i` alone. Relations `A' * V = U * A` between rectangular matrices, such as
those given by changes of basis `U` and `V`, are compatible with products and with block diagonal
matrices of Kronecker products, and for invertible `U` and `V` they preserve and reflect equality.

## Main results

* `Matrix.mul_blockDiagonal'_one_kronecker_apply`, `Matrix.mul_blockDiagonal'_kronecker_one_apply`,
  `Matrix.blockDiagonal'_one_kronecker_mul_apply` and
  `Matrix.blockDiagonal'_kronecker_one_mul_apply`: entries of products with block diagonal
  matrices of Kronecker products with an identity matrix.
* `Matrix.blockDiagonal'_kronecker_mul_eq_mul`: relations between the factors in each block give a
  relation between the block diagonal matrices of Kronecker products.
* `Matrix.mul_mul_eq_mul_mul_of_mul_eq_mul_of_mul_eq_mul`: the relations compose along a product.
* `Matrix.eq_iff_eq_of_mul_units_eq_units_mul`: for invertible `U` and `V`, two matrices are equal
  exactly when the matrices related to them are.
-/

public section

open scoped Kronecker

namespace Matrix

section Blocks

variable {R : Type*} [Semiring R] {ι l : Type*} [Fintype ι] [DecidableEq ι]
  {m p q : ι → Type*} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)]

/-- Multiplying on the right by a block diagonal matrix with blocks `1 ⊗ M i`. -/
theorem mul_blockDiagonal'_one_kronecker_apply [∀ i, Fintype (p i)]
    (A : Matrix l (Σ i, m i × p i) R) (M : ∀ i, Matrix (p i) (q i) R) (x : l) (i : ι) (k : m i)
    (s : q i) :
    (A * blockDiagonal' fun i ↦ (1 : Matrix (m i) (m i) R) ⊗ₖ M i) x ⟨i, k, s⟩ =
      ∑ r, A x ⟨i, k, r⟩ * M i r s := by
  refine (congr_fun₂ (submatrix_mul_blockDiagonal' A
    (fun i ↦ (1 : Matrix (m i) (m i) R) ⊗ₖ M i) id i) x (k, s)).trans ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single k fun k' hk ↦
    Fintype.sum_eq_zero _ fun r ↦ by simp [hk]]
  simp

/-- Multiplying on the right by a block diagonal matrix with blocks `M i ⊗ 1`. -/
theorem mul_blockDiagonal'_kronecker_one_apply [∀ i, Fintype (p i)]
    (A : Matrix l (Σ i, p i × m i) R) (M : ∀ i, Matrix (p i) (q i) R) (x : l) (i : ι) (s : q i)
    (k : m i) :
    (A * blockDiagonal' fun i ↦ M i ⊗ₖ (1 : Matrix (m i) (m i) R)) x ⟨i, s, k⟩ =
      ∑ r, A x ⟨i, r, k⟩ * M i r s := by
  refine (congr_fun₂ (submatrix_mul_blockDiagonal' A
    (fun i ↦ M i ⊗ₖ (1 : Matrix (m i) (m i) R)) id i) x (s, k)).trans ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun r ↦ ?_
  rw [Fintype.sum_eq_single k fun k' hk ↦ by simp [hk]]
  simp

/-- Multiplying on the left by a block diagonal matrix with blocks `1 ⊗ M i`. -/
theorem blockDiagonal'_one_kronecker_mul_apply [∀ i, Fintype (q i)]
    (M : ∀ i, Matrix (p i) (q i) R) (A : Matrix (Σ i, m i × q i) l R) (i : ι) (k : m i) (r : p i)
    (y : l) :
    ((blockDiagonal' fun i ↦ (1 : Matrix (m i) (m i) R) ⊗ₖ M i) * A) ⟨i, k, r⟩ y =
      ∑ s, M i r s * A ⟨i, k, s⟩ y := by
  refine (congr_fun₂ (submatrix_blockDiagonal'_mul
    (fun i ↦ (1 : Matrix (m i) (m i) R) ⊗ₖ M i) A i id) (k, r) y).trans ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single k fun k' hk ↦
    Fintype.sum_eq_zero _ fun s ↦ by simp [hk.symm]]
  simp

/-- Multiplying on the left by a block diagonal matrix with blocks `M i ⊗ 1`. -/
theorem blockDiagonal'_kronecker_one_mul_apply [∀ i, Fintype (q i)]
    (M : ∀ i, Matrix (p i) (q i) R) (A : Matrix (Σ i, q i × m i) l R) (i : ι) (r : p i) (k : m i)
    (y : l) :
    ((blockDiagonal' fun i ↦ M i ⊗ₖ (1 : Matrix (m i) (m i) R)) * A) ⟨i, r, k⟩ y =
      ∑ s, M i r s * A ⟨i, s, k⟩ y := by
  refine (congr_fun₂ (submatrix_blockDiagonal'_mul
    (fun i ↦ M i ⊗ₖ (1 : Matrix (m i) (m i) R)) A i id) (r, k) y).trans ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun s ↦ ?_
  rw [Fintype.sum_eq_single k fun k' hk ↦ by simp [hk.symm]]
  simp

end Blocks

/-- Relations `M' i * V i = U i * M i` and `L' i * W i = T i * L i` between the two factors in each
block give the same relation between the block diagonal matrices with blocks `M' i ⊗ L' i` and
`M i ⊗ L i`, through the block diagonal matrices with blocks `U i ⊗ T i` and `V i ⊗ W i`. -/
theorem blockDiagonal'_kronecker_mul_eq_mul {R ι : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] {m m' n n' p p' q q' : ι → Type*} [∀ i, Fintype (m i)] [∀ i, Fintype (n' i)]
    [∀ i, Fintype (p i)] [∀ i, Fintype (q' i)] {M : ∀ i, Matrix (m i) (n i) R}
    {M' : ∀ i, Matrix (m' i) (n' i) R} {L : ∀ i, Matrix (p i) (q i) R}
    {L' : ∀ i, Matrix (p' i) (q' i) R} {U : ∀ i, Matrix (m' i) (m i) R}
    {V : ∀ i, Matrix (n' i) (n i) R} {T : ∀ i, Matrix (p' i) (p i) R}
    {W : ∀ i, Matrix (q' i) (q i) R} (hM : ∀ i, M' i * V i = U i * M i)
    (hL : ∀ i, L' i * W i = T i * L i) :
    (blockDiagonal' fun i ↦ M' i ⊗ₖ L' i) * (blockDiagonal' fun i ↦ V i ⊗ₖ W i) =
      (blockDiagonal' fun i ↦ U i ⊗ₖ T i) * blockDiagonal' fun i ↦ M i ⊗ₖ L i := by
  simp only [← blockDiagonal'_mul, ← mul_kronecker_mul, hM, hL]

/-- If `A' * V = U * A` and `B' * W = V * B`, then `A' * B' * W = U * (A * B)`. The case `A' = A`,
`B' = B` is `Matrix.mul_mul_eq_mul_mul_of_mul_eq_mul`, for matrices intertwining square matrices. -/
theorem mul_mul_eq_mul_mul_of_mul_eq_mul_of_mul_eq_mul {R l l' m m' n n' : Type*}
    [NonUnitalSemiring R] [Fintype l] [Fintype m] [Fintype m'] [Fintype n'] {A : Matrix l m R}
    {A' : Matrix l' m' R} {B : Matrix m n R} {B' : Matrix m' n' R} {U : Matrix l' l R}
    {V : Matrix m' m R} {W : Matrix n' n R} (hA : A' * V = U * A) (hB : B' * W = V * B) :
    A' * B' * W = U * (A * B) := by
  rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]

/-- If `A' * V = U * A` and `B' * V = U * B` with `U` and `V` invertible, then `A' = B'` exactly
when `A = B`. -/
theorem eq_iff_eq_of_mul_units_eq_units_mul {R l m : Type*} [Semiring R] [Fintype l] [Fintype m]
    [DecidableEq l] [DecidableEq m]
    {A A' B B' : Matrix l m R} (U : (Matrix l l R)ˣ) (V : (Matrix m m R)ˣ)
    (hA : A' * V.val = U.val * A) (hB : B' * V.val = U.val * B) : A' = B' ↔ A = B := by
  constructor
  · intro h
    have h' : U.val * A = U.val * B := by rw [← hA, ← hB, h]
    simpa [← Matrix.mul_assoc] using congrArg (U.inv * ·) h'
  · intro h
    have h' : A' * V.val = B' * V.val := by rw [hA, hB, h]
    simpa [Matrix.mul_assoc] using congrArg (· * V.inv) h'

end Matrix
