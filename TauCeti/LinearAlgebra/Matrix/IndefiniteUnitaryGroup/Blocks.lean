/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup

/-!
# Block identities for the indefinite unitary group
-/

public section

open Matrix LieAlgebra.Orthogonal

namespace TauCeti.Matrix.indefiniteUnitaryGroup

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
variable {R : Type*} [CommRing R] [StarRing R]

/-- The identity element of the indefinite unitary group has the identity matrix. -/
theorem val_one :
    ((1 : indefiniteUnitaryGroup p q R).val : Matrix (p ⊕ q) (p ⊕ q) R) = 1 := by
  rw [Subgroup.coe_one, GeneralLinearGroup.coe_one]

/-- Multiplication in the indefinite unitary group is matrix multiplication on the values. -/
theorem val_mul (g h : indefiniteUnitaryGroup p q R) :
    ((g * h).val : Matrix (p ⊕ q) (p ⊕ q) R) = (g.val : Matrix (p ⊕ q) (p ⊕ q) R) * h.val := by
  rw [Subgroup.coe_mul, GeneralLinearGroup.coe_mul]

/-- The diagonal blocks of the two indefinite-unitary identities give these Gram identities. -/
private theorem block_gram (g : indefiniteUnitaryGroup p q R) :
    let M : Matrix (p ⊕ q) (p ⊕ q) R := g.val
    M.toBlocks₁₁ᴴ * M.toBlocks₁₁ = 1 + M.toBlocks₂₁ᴴ * M.toBlocks₂₁ ∧
    M.toBlocks₂₂ᴴ * M.toBlocks₂₂ = 1 + M.toBlocks₁₂ᴴ * M.toBlocks₁₂ ∧
    M.toBlocks₂₂ * M.toBlocks₂₂ᴴ = 1 + M.toBlocks₂₁ * M.toBlocks₂₁ᴴ := by
  dsimp only
  have hl := mem_unitaryGroupOf_iff.mp g.property
  have hr := mem_indefiniteUnitaryGroup_iff'.1 g.property
  rw [star_eq_conjTranspose] at hl hr
  conv_lhs at hl => rw [← fromBlocks_toBlocks (g.val : Matrix (p ⊕ q) (p ⊕ q) R)]
  conv_lhs at hr => rw [← fromBlocks_toBlocks (g.val : Matrix (p ⊕ q) (p ⊕ q) R)]
  simp only [indefiniteDiagonal_eq_fromBlocks, fromBlocks_conjTranspose, fromBlocks_multiply,
    Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_neg, Matrix.neg_mul] at hl hr
  have hA := congrArg Matrix.toBlocks₁₁ hl
  have hD := congrArg Matrix.toBlocks₂₂ hl
  have hD' := congrArg Matrix.toBlocks₂₂ hr
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂] at hA hD hD'
  simp only [← sub_eq_add_neg] at hA hD hD'
  exact ⟨eq_add_of_sub_eq hA,
    eq_add_of_sub_eq (by simpa only [neg_sub, neg_neg] using congrArg Neg.neg hD),
    eq_add_of_sub_eq (by simpa only [neg_sub, neg_neg] using congrArg Neg.neg hD')⟩

/-- The upper-left block `A` of `g ∈ U(p, q)` satisfies `Aᴴ * A = 1 + Cᴴ * C`, where `C` is the
lower-left block. -/
theorem conjTranspose_toBlocks₁₁_mul_toBlocks₁₁ (g : indefiniteUnitaryGroup p q R) :
    (g.val : Matrix (p ⊕ q) (p ⊕ q) R).toBlocks₁₁ᴴ * (g.val : Matrix (p ⊕ q) (p ⊕ q) R).toBlocks₁₁ =
      1 + (g.val : Matrix (p ⊕ q) (p ⊕ q) R).toBlocks₂₁ᴴ *
        (g.val : Matrix (p ⊕ q) (p ⊕ q) R).toBlocks₂₁ :=
  (block_gram g).1

/-- The lower-right block `D` of `g ∈ U(p, q)` satisfies `Dᴴ * D = 1 + Bᴴ * B`, where `B` is the
upper-right block. -/
theorem conjTranspose_toBlocks₂₂_mul_toBlocks₂₂ (g : indefiniteUnitaryGroup p q R) :
    (g.val : Matrix (p ⊕ q) (p ⊕ q) R).toBlocks₂₂ᴴ * (g.val : Matrix (p ⊕ q) (p ⊕ q) R).toBlocks₂₂ =
      1 + (g.val : Matrix (p ⊕ q) (p ⊕ q) R).toBlocks₁₂ᴴ *
        (g.val : Matrix (p ⊕ q) (p ⊕ q) R).toBlocks₁₂ :=
  (block_gram g).2.1

/-- The lower-right block `D` of `g ∈ U(p, q)` satisfies `D * Dᴴ = 1 + C * Cᴴ`, where `C` is the
lower-left block. -/
theorem toBlocks₂₂_mul_conjTranspose_toBlocks₂₂ (g : indefiniteUnitaryGroup p q R) :
    (g.val : Matrix (p ⊕ q) (p ⊕ q) R).toBlocks₂₂ * (g.val : Matrix (p ⊕ q) (p ⊕ q) R).toBlocks₂₂ᴴ =
      1 + (g.val : Matrix (p ⊕ q) (p ⊕ q) R).toBlocks₂₁ *
        (g.val : Matrix (p ⊕ q) (p ⊕ q) R).toBlocks₂₁ᴴ :=
  (block_gram g).2.2

end TauCeti.Matrix.indefiniteUnitaryGroup
