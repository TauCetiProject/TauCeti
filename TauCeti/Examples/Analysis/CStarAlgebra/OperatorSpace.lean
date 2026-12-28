/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.OperatorSpace.Concrete
import TauCeti.Analysis.CStarAlgebra.Matrix.Rectangular

/-!
# Entrywise supremum norms are not an operator space structure

The entrywise supremum norms on the matrices over `ℂ` are not the matrix norms of an operator
space (`not_exists_operatorSpace_entrywise_sup`). Ruan's second axiom fails for the all-ones
`2 × 2` matrix `x` and `α = [1, 1]`, `β = αᵀ`: here `‖α‖ = ‖β‖ = √2`, so the axiom would bound
`α x β = 4` by `2`.
-/

public section

open Matrix CStarMatrix
open scoped ComplexOrder

namespace TauCeti.OperatorSpaceExample

section Entrywise

/-- The all-ones row of length two has operator norm at most `√2`. -/
private theorem norm_ones_row_sq :
    ‖ofMatrix (of fun _ _ ↦ 1 : Matrix (Fin 1) (Fin 2) ℂ)‖ ^ 2 ≤ 2 := by
  refine norm_ofMatrix_sq_le_of_orthogonal_rows zero_le_two
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim) fun i ↦ ?_
  simp

/-- The all-ones column of length two has operator norm at most `√2`. -/
private theorem norm_ones_col_sq :
    ‖ofMatrix (of fun _ _ ↦ 1 : Matrix (Fin 2) (Fin 1) ℂ)‖ ^ 2 ≤ 2 := by
  convert norm_ones_row_sq using 2
  rw [← norm_conjTranspose]
  congr 1
  ext
  simp

/-- **The entrywise supremum norms on matrices are not an operator space structure on `ℂ`**: no
operator space structure on `ℂ` gives every square matrix the largest absolute value of its
entries as its norm. -/
theorem not_exists_operatorSpace_entrywise_sup :
    ¬∃ s : OperatorSpace ℂ, ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) ℂ),
      s.matrixNorm x = ‖fun i j ↦ x i j‖ := by
  rintro ⟨s, hs⟩
  have h := s.matrixNorm_scalarMulMul_le (of fun _ _ ↦ 1 : Matrix (Fin 1) (Fin 2) ℂ)
    (of fun _ _ ↦ 1 : Matrix (Fin 2) (Fin 2) ℂ) (of fun _ _ ↦ 1 : Matrix (Fin 2) (Fin 1) ℂ)
  rw [hs, hs] at h
  have h4 : ‖fun i j ↦ scalarMulMul (of fun _ _ ↦ 1 : Matrix (Fin 1) (Fin 2) ℂ)
      (of fun _ _ ↦ 1 : Matrix (Fin 2) (Fin 2) ℂ)
      (of fun _ _ ↦ 1 : Matrix (Fin 2) (Fin 1) ℂ) i j‖ = 4 := by
    have : (fun i j ↦ scalarMulMul (of fun _ _ ↦ 1 : Matrix (Fin 1) (Fin 2) ℂ)
        (of fun _ _ ↦ 1 : Matrix (Fin 2) (Fin 2) ℂ)
        (of fun _ _ ↦ 1 : Matrix (Fin 2) (Fin 1) ℂ) i j) = fun _ _ ↦ (4 : ℂ) := by
      ext
      norm_num [scalarMulMul_apply]
    rw [this]
    simp
  have h1 : ‖fun i j : Fin 2 ↦ (of fun _ _ ↦ 1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ = 1 := by
    simp
  rw [h4, h1, mul_one] at h
  nlinarith [norm_ones_row_sq, norm_ones_col_sq, two_mul_le_add_sq
    ‖ofMatrix (of fun _ _ ↦ 1 : Matrix (Fin 1) (Fin 2) ℂ)‖
    ‖ofMatrix (of fun _ _ ↦ 1 : Matrix (Fin 2) (Fin 1) ℂ)‖]

end Entrywise

end TauCeti.OperatorSpaceExample
