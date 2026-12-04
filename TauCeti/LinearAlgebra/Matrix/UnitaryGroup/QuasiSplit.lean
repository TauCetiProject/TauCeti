/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form

/-!
# The block equations of the quasi-split unitary group `U(n, n)`

The unitary group `U(n, n)` of the skew-hermitian form with Gram matrix
`Matrix.J n R = [[0, -1], [1, 0]]` is `Matrix.unitaryGroupOf (Matrix.J n R)`. A block matrix
`[[A, B], [C, D]]` lies in it exactly when `Cᴴ A = Aᴴ C`, `Dᴴ B = Bᴴ D` and `Aᴴ D - Cᴴ B = 1`
(`Matrix.mem_unitaryGroupOf_J_iff`). The fourth block equation `Dᴴ A - Bᴴ C = 1` is the conjugate
transpose of the third (`Matrix.conjTranspose_mul_sub_conjTranspose_mul_eq_one_comm`).

## Main results

* `Matrix.star_mul_J_mul_eq_J_iff`: the block equations of `star M * J * M = J`.
* `Matrix.mem_unitaryGroupOf_J_iff`: the block equations of `U(n, n)`.
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n]

/-- The equation `Aᴴ D - Cᴴ B = 1` is equivalent to its conjugate transpose `Dᴴ A - Bᴴ C = 1`. -/
theorem conjTranspose_mul_sub_conjTranspose_mul_eq_one_comm [DecidableEq n] [Ring R] [StarRing R]
    {A B C D : Matrix n n R} : Aᴴ * D - Cᴴ * B = 1 ↔ Dᴴ * A - Bᴴ * C = 1 := by
  constructor <;> intro h <;>
    simpa [conjTranspose_sub, conjTranspose_mul] using congrArg conjTranspose h

variable [CommRing R] [StarRing R] [DecidableEq n]

/-- **The block equations of `U(n, n)`.** A block matrix `M = [[A, B], [C, D]]` preserves the
skew-hermitian form of Gram matrix `Matrix.J n R = [[0, -1], [1, 0]]`, that is
`star M * J * M = J`, exactly when `Cᴴ A = Aᴴ C`, `Dᴴ B = Bᴴ D` and `Aᴴ D - Cᴴ B = 1`. -/
theorem star_mul_J_mul_eq_J_iff (M : Matrix (n ⊕ n) (n ⊕ n) R) :
    star M * J n R * M = J n R ↔
      M.toBlocks₂₁ᴴ * M.toBlocks₁₁ = M.toBlocks₁₁ᴴ * M.toBlocks₂₁ ∧
        M.toBlocks₂₂ᴴ * M.toBlocks₁₂ = M.toBlocks₁₂ᴴ * M.toBlocks₂₂ ∧
        M.toBlocks₁₁ᴴ * M.toBlocks₂₂ - M.toBlocks₂₁ᴴ * M.toBlocks₁₂ = 1 := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  set A := M.toBlocks₁₁
  set B := M.toBlocks₁₂
  set C := M.toBlocks₂₁
  set D := M.toBlocks₂₂
  -- `Mᴴ J M = [[Cᴴ A - Aᴴ C, Cᴴ B - Aᴴ D], [Dᴴ A - Bᴴ C, Dᴴ B - Bᴴ D]]`, whose lower-left block is
  -- minus the conjugate transpose of its upper-right block.
  rw [star_eq_conjTranspose, J, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_inj]
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero]
  constructor
  · rintro ⟨h₁₁, h₁₂, -, h₂₂⟩
    refine ⟨(add_neg_eq_zero.1 h₁₁), (add_neg_eq_zero.1 h₂₂), ?_⟩
    rw [← neg_neg (1 : Matrix n n R), ← h₁₂]
    abel
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨by rw [h₁]; abel, ?_, ?_, by rw [h₂]; abel⟩
    · rw [← h₃]
      abel
    · rw [← conjTranspose_mul_sub_conjTranspose_mul_eq_one_comm.1 h₃]
      abel

/-- **The block equations of `U(n, n)`.** An invertible block matrix `g = [[A, B], [C, D]]` lies in
the unitary group of `Matrix.J n R = [[0, -1], [1, 0]]` exactly when `Cᴴ A = Aᴴ C`, `Dᴴ B = Bᴴ D`
and `Aᴴ D - Cᴴ B = 1`. -/
theorem mem_unitaryGroupOf_J_iff {g : GL (n ⊕ n) R} :
    g ∈ unitaryGroupOf (J n R) ↔
      (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₁ᴴ * (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₁ =
          (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₁ᴴ *
            (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₁ ∧
        (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₂ᴴ * (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₂ =
          (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₂ᴴ *
            (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₂ ∧
        (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₁ᴴ * (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₂ -
          (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₁ᴴ *
            (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₂ = 1 := by
  rw [mem_unitaryGroupOf_iff, star_mul_J_mul_eq_J_iff]

end Matrix
