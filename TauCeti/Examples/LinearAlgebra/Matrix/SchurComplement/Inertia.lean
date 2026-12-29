/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Data.Fin.Sum
import TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks
import TauCeti.LinearAlgebra.Matrix.Signature

/-!
# A counterexample to Haynsworth's inertia formula

Over a linearly ordered field, the exchange matrix shows that the positive index need
not be additive when `A G B ≠ B`, even if `A G A = A`. The negative indices still add
in this example.

## References

For the formula, see G. P. H. Styan, *Schur complements and linear statistical models*
(1985), (1.50)–(1.52).
-/

public section

open Matrix

namespace TauCeti.SchurComplementExamples

/-- Haynsworth's inertia formula can fail without `A G B = B`. The exchange matrix has
indices `(1, 1)` over every linearly ordered field. Its zero pivot and complement have indices
`(0, 0)` and `(0, 1)` respectively. -/
theorem sigPos_fromBlocks_ne_add_sigPos_sub (K : Type*) [Field K] [LinearOrder K]
    [IsOrderedRing K] :
    let +zeta A : Matrix Unit Unit K := 0
    let +zeta B : Matrix Unit Unit K := 1
    let +zeta G : Matrix Unit Unit K := 1
    let +zeta D : Matrix Unit Unit K := 0
    let +zeta M := fromBlocks A B Bᵀ D
    let +zeta S := D - Bᵀ * G * B
    Aᵀ = A ∧ A * G * A = A ∧ A * G * B ≠ B ∧
      (sigPos M.toQuadraticForm', sigNeg M.toQuadraticForm') = (1, 1) ∧
      (sigPos A.toQuadraticForm', sigNeg A.toQuadraticForm') = (0, 0) ∧
      S = -1 ∧ (sigPos S.toQuadraticForm', sigNeg S.toQuadraticForm') = (0, 1) ∧
      sigPos M.toQuadraticForm' ≠ sigPos A.toQuadraticForm' + sigPos S.toQuadraticForm' := by
  refine ⟨by simp, by simp, by simp, ?_⟩
  simp only [transpose_one, Matrix.mul_one, zero_sub, Prod.mk.injEq, true_and]
  set M : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K := fromBlocks 0 1 1 0
  have hs := sigPos_add_sigNeg_toQuadraticForm' (A := M)
    (by simp [IsSymm, M, fromBlocks_transpose])
  have hr : M.rank = 2 := by simp [rank_of_det_ne_zero (A := M) (by simp [M])]
  rw [hr] at hs
  -- The two coordinates give the Gram matrix of the hyperbolic plane.
  have hsig : M.signature = 0 := by
    have h : M.submatrix unitSumUnitEquivFinTwo.symm unitSumUnitEquivFinTwo.symm =
        !![0, 1; 1, 0] := by
      rw [eta_fin_two (M.submatrix _ _)]
      simp [M]
    rw [← signature_submatrix_equiv_self unitSumUnitEquivFinTwo M, h, signature_hyperbolicGram]
  rw [signature_def] at hsig
  have hz := sigPos_add_sigNeg_toQuadraticForm' (A := (0 : Matrix Unit Unit K)) (by simp)
  rw [rank_zero] at hz
  have hi : sigPos (-1 : Matrix Unit Unit K).toQuadraticForm' = 0 ∧
      sigNeg (-1 : Matrix Unit Unit K).toQuadraticForm' = 1 := by
    rw [toQuadraticForm'_neg, ← diagonal_one', toQuadraticForm'_diagonal]
    simp [QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares,
      not_lt.mpr (zero_le_one : (0 : K) ≤ 1)]
  refine ⟨?_, ?_, hi, ?_⟩ <;> omega

end TauCeti.SchurComplementExamples
