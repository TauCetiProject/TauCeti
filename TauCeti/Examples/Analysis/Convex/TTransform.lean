/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Majorization.TTransform

import Mathlib.Tactic.FinCases

/-!
# Checks for T-transforms

For similarly ordered vectors with `n` coordinates, `x ≺ y` is witnessed by at most `n - 1`
T-transforms (`TauCeti.majorizes_iff_exists_list_isTTransform_of_monovary`). This file checks that
the order hypothesis cannot be dropped: `(1, 7, 7, 1) ≺ (3, 2, 0, 11)`, but no product of at most
three T-transforms carries `(3, 2, 0, 11)` to `(1, 7, 7, 1)`.

The reason is that no proper nonempty set of coordinates has the same sum in the two vectors, so
three transfers would have to join the four coordinates in a tree. Every transferred amount is then
determined, and none of the finitely many choices consists of transfers from a larger coordinate to
a smaller one of at most their difference.
-/

public section

open Matrix

namespace TauCeti.Examples.TTransform

/-- `(1, 7, 7, 1)` is majorized by `(3, 2, 0, 11)`: the decreasing rearrangements `(7, 7, 1, 1)` and
`(11, 3, 2, 0)` have prefix sums `7, 14, 15, 16` and `11, 14, 16, 16`. -/
theorem majorizes_one_seven_seven_one : Majorizes (![1, 7, 7, 1] : Fin 4 → ℝ) ![3, 2, 0, 11] := by
  have h : Majorizes (![7, 7, 1, 1] : Fin 4 → ℝ) ![11, 3, 2, 0] := by
    refine (majorizes_iff_prefixSum_of_antitone ?_ ?_).2 ⟨fun k ↦ ?_, ?_⟩
    · refine Fin.antitone_iff_succ_le.2 fun i ↦ ?_
      fin_cases i <;> norm_num
    · refine Fin.antitone_iff_succ_le.2 fun i ↦ ?_
      fin_cases i <;> norm_num
    · rcases k with _ | _ | _ | _ | k <;>
        norm_num [prefixSum_def, Finset.sum_filter, Fin.sum_univ_four]
    · norm_num [Fin.sum_univ_four]
  rw [← majorizes_comp_perm_left_iff (Equiv.swap 0 2),
    ← majorizes_comp_perm_right_iff (finRotate 4).symm]
  convert h using 1 <;> ext i <;> fin_cases i <;> rfl

/-- What a T-transform does to the vector `(a, b, c, d)`: two of the coordinates stay, the sum of
the other two is preserved, and their new values lie between the old ones. -/
private def Step (x y : Fin 4 → ℝ) (i j k l : Fin 4) : Prop :=
  y k = x k ∧ y l = x l ∧ y i + y j = x i + x j ∧
    (x i ≤ y i ∧ y i ≤ x j ∨ x j ≤ y i ∧ y i ≤ x i)

private theorem step_mulVec {T : Matrix (Fin 4) (Fin 4) ℝ} (hT : T.IsTTransform)
    (x : Fin 4 → ℝ) :
    Step x (T *ᵥ x) 0 1 2 3 ∨ Step x (T *ᵥ x) 0 2 1 3 ∨ Step x (T *ᵥ x) 0 3 1 2 ∨
      Step x (T *ᵥ x) 1 2 0 3 ∨ Step x (T *ᵥ x) 1 3 0 2 ∨ Step x (T *ᵥ x) 2 3 0 1 := by
  obtain ⟨i, j, δ, hδ, hδ', h⟩ := hT.exists_mulVec_eq_robinHood x
  rw [h]
  fin_cases i <;> fin_cases j <;> simp [Step] at hδ' ⊢ <;> grind

/-- **The bound `n - 1` needs similarly ordered vectors.** Although `(1, 7, 7, 1)` is majorized by
`(3, 2, 0, 11)` (`majorizes_one_seven_seven_one`), it is not obtained from it by three or fewer
T-transforms. -/
theorem not_exists_list_isTTransform_one_seven_seven_one :
    ¬ ∃ L : List (Matrix (Fin 4) (Fin 4) ℝ), L.length ≤ Fintype.card (Fin 4) - 1 ∧
      (∀ T ∈ L, T.IsTTransform) ∧ ![1, 7, 7, 1] = L.prod *ᵥ ![3, 2, 0, 11] := by
  rintro ⟨L, hlen, hL, hx⟩
  -- Pad the list with identity matrices to exactly three factors.
  obtain ⟨A, B, C, hA, hB, hC, hprod⟩ : ∃ A B C : Matrix (Fin 4) (Fin 4) ℝ,
      A.IsTTransform ∧ B.IsTTransform ∧ C.IsTTransform ∧ L.prod = A * (B * C) := by
    have h1 : (1 : Matrix (Fin 4) (Fin 4) ℝ).IsTTransform := isTTransform_one
    rcases L with _ | ⟨A, _ | ⟨B, _ | ⟨C, _ | ⟨D, L⟩⟩⟩⟩
    · exact ⟨1, 1, 1, h1, h1, h1, by simp⟩
    · exact ⟨A, 1, 1, hL A (by simp), h1, h1, by simp⟩
    · exact ⟨A, B, 1, hL A (by simp), hL B (by simp), h1, by simp⟩
    · exact ⟨A, B, C, hL A (by simp), hL B (by simp), hL C (by simp), by simp⟩
    · simp at hlen
      omega
  rw [hprod, ← mulVec_mulVec, ← mulVec_mulVec] at hx
  have h₁ := step_mulVec hC ![3, 2, 0, 11]
  have h₂ := step_mulVec hB (C *ᵥ ![3, 2, 0, 11])
  have h₃ := step_mulVec hA (B *ᵥ C *ᵥ ![3, 2, 0, 11])
  rw [← hx] at h₃
  generalize B *ᵥ C *ᵥ ![3, 2, 0, 11] = z at h₂ h₃
  generalize C *ᵥ ![3, 2, 0, 11] = y at h₁ h₂
  clear hx
  simp only [Step, cons_val] at h₁ h₂ h₃
  grind

end TauCeti.Examples.TTransform
