/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks

/-!
# Counterexamples for Schur's determinant formula

For square blocks of the same size with `A * C = C * A`, `Matrix.det_fromBlocks_of_commute`
gives `det [[A, B], [C, D]] = det (A * D - C * B)`. Two examples with two-by-two blocks
over any nontrivial commutative ring show what can go wrong if we reverse `C * B` or
drop commutation.

## References

For the formula, see G. P. H. Styan, *Schur complements and linear statistical models*
(1985), (1.6).
-/

public section

open Matrix

namespace TauCeti.SchurComplementExamples

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Even when `A` and `C` commute, replacing `C * B` by `B * C` in Schur's determinant
formula can change the right-hand side from one to zero. -/
theorem det_fromBlocks_ne_det_mul_sub_mul_swap_of_commute :
    let +zeta A : Matrix (Fin 2) (Fin 2) R := !![1, -1; 1, 0]
    let +zeta B : Matrix (Fin 2) (Fin 2) R := !![-1, 0; -1, -1]
    let +zeta C := 1 - A
    let +zeta D : Matrix (Fin 2) (Fin 2) R := !![-1, 1; 1, -1]
    Commute A C ∧ (fromBlocks A B C D).det = 1 ∧ (A * D - C * B).det = 1 ∧
      (A * D - B * C).det = 0 ∧ (fromBlocks A B C D).det ≠ (A * D - B * C).det := by
  set A : Matrix (Fin 2) (Fin 2) R := !![1, -1; 1, 0]
  have h : Commute A (1 - A) := (Commute.one_right A).sub_right (Commute.refl A)
  rw [det_fromBlocks_of_commute h]
  refine ⟨h, ?_⟩
  norm_num [A, det_fin_two, Matrix.sub_mul, Matrix.mul_sub]

/-- When `A` and `C` do not commute, the block matrix can have determinant zero even
though `A * D - C * B` has determinant one. -/
theorem det_fromBlocks_ne_det_mul_sub_mul_of_not_commute :
    let +zeta A : Matrix (Fin 2) (Fin 2) R := !![-1, 1; -1, 0]
    let +zeta B : Matrix (Fin 2) (Fin 2) R := !![1, 0; -1, -1]
    let +zeta C : Matrix (Fin 2) (Fin 2) R := !![-1, 0; 0, 0]
    let +zeta D : Matrix (Fin 2) (Fin 2) R := !![0, -1; 0, 0]
    ¬Commute A C ∧ (fromBlocks A B C D).det = 0 ∧ (A * D - C * B).det = 1 ∧
      (fromBlocks A B C D).det ≠ (A * D - C * B).det := by
  set M := fromBlocks _ _ _ _
  set X : Matrix (Fin 2) (Fin 2) R := _ - _
  have h₀ : M.det = 0 := by
    apply det_eq_zero_of_row_eq_zero (Sum.inr 1)
    rintro (j | j) <;> fin_cases j <;> simp [M]
  have h₁ : X.det = 1 := by norm_num [X, det_fin_two]
  have hne : M.det ≠ X.det := by simp [h₀, h₁]
  exact ⟨fun h ↦ hne (det_fromBlocks_of_commute h), h₀, h₁, hne⟩

end TauCeti.SchurComplementExamples
