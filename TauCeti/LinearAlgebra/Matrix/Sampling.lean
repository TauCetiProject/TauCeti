/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Averaging
import TauCeti.Data.Matrix.DotProduct

/-!
# Sampling from a decomposition of the identity

In the Fisher bound for a Delsarte design, the primitive idempotents decompose the identity.
For a square of a low-degree function, each nonconstant component vanishes either on the
function side or on the design indicator side of the pairing. Only the average contributes.
-/

public section

open Finset Matrix

namespace TauCeti.Matrix

/-- A subset samples the sum of a function in proportion to its size if the averaging matrix
is the only term of a decomposition of the identity that can contribute to their pairing.
Using the indicator as a row vector avoids requiring the matrices to be symmetric. -/
theorem sum_eq_card_div_card_mul_sum_of_vecMul_eq_zero_or_mulVec_eq_zero
    {K X ι : Type*} [Field K] [Fintype X] [DecidableEq X]
    [Fintype ι] {E : ι → Matrix X X K} {i₀ : ι} (hsum : ∑ i, E i = 1)
    (havg : E i₀ = averaging K X) {Y : Finset X} {g : X → K}
    (h : ∀ i ≠ i₀, (Y : Set X).indicator 1 ᵥ* E i = 0 ∨ E i *ᵥ g = 0) :
    ∑ x ∈ Y, g x = (#Y : K) / Fintype.card X * ∑ x, g x := by
  classical
  rw [← indicator_one_dotProduct]
  calc
    _ = (Y : Set X).indicator 1 ⬝ᵥ ((∑ i, E i) *ᵥ g) := by rw [hsum, one_mulVec]
    _ = (Y : Set X).indicator 1 ⬝ᵥ (E i₀ *ᵥ g) := by
      rw [sum_mulVec, dotProduct_sum, sum_eq_single i₀]
      · intro i _ hi
        rcases h i hi with hrow | hcol
        · rw [dotProduct_mulVec, hrow, zero_dotProduct]
        · rw [hcol, dotProduct_zero]
      · simp
    _ = _ := by
      rw [havg, averaging_eq_inv_card_smul_of_one, smul_mulVec, of_const_mulVec,
        indicator_one_dotProduct]
      simp only [Pi.smul_apply, smul_eq_mul, one_mul, sum_const, nsmul_eq_mul, div_eq_mul_inv,
        mul_assoc]

end TauCeti.Matrix
