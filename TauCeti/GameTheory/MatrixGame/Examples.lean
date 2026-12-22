/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.MatrixGame
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith

/-!
# Examples of matrix games

The values of three small zero-sum matrix games, each computed from an explicit mixed Nash
equilibrium with `Matrix.iSup_iInf_payoff_eq_payoff`, and the two orientations of the minimax
theorem on a game with a single column. They test the conventions of `Matrix.payoff`: the row
player maximizes in `Matrix.exists_mixedNash` and minimizes in `Matrix.exists_saddle_point`.

* `TauCeti.iSup_iInf_payoff_matchingPennies`: in matching pennies `!![1, -1; -1, 1]` both players
  mix uniformly, and the value is `0`.
* `TauCeti.iSup_iInf_payoff_diagonal_two_one`: in `!![2, 0; 0, 1]` both players play
  `(1/3, 2/3)`, and the value is `2/3`.
* `TauCeti.iSup_iInf_payoff_oneColumn`, `TauCeti.isSaddlePointOn_payoff_oneColumn`: in the
  one-column game `!![1; 0]`, the maximizing row player plays the first row and the value is `1`,
  while the minimizing row strategy of a saddle point plays the second row.
-/

public section

open Matrix

namespace TauCeti

/-- Matching pennies `!![1, -1; -1, 1]` has value `0`, attained by both players mixing
uniformly. -/
theorem iSup_iInf_payoff_matchingPennies :
    ⨆ x : simplex (Fin 2), ⨅ y : simplex (Fin 2), (!![1, -1; -1, 1] : Matrix _ _ ℝ).payoff x y =
      0 := by
  have hs : ![1 / 2, 1 / 2] ∈ simplex (Fin 2) := by
    simp only [mem_simplex_iff, Fin.forall_fin_two, Fin.sum_univ_two]
    norm_num
  rw [iSup_iInf_payoff_eq_payoff _ hs hs]
  · simp [payoff_eq_sum, Fin.sum_univ_two]
  · intro x _
    simp [payoff_eq_sum, Fin.sum_univ_two]
  · intro y _
    simp [payoff_eq_sum, Fin.sum_univ_two]
    linarith

/-- The game `!![2, 0; 0, 1]` has value `2/3`, attained by both players playing `(1/3, 2/3)`. -/
theorem iSup_iInf_payoff_diagonal_two_one :
    ⨆ x : simplex (Fin 2), ⨅ y : simplex (Fin 2), (!![2, 0; 0, 1] : Matrix _ _ ℝ).payoff x y =
      2 / 3 := by
  have hs : ![1 / 3, 2 / 3] ∈ simplex (Fin 2) := by
    simp only [mem_simplex_iff, Fin.forall_fin_two, Fin.sum_univ_two]
    norm_num
  rw [iSup_iInf_payoff_eq_payoff _ hs hs]
  · simp [payoff_eq_sum, Fin.sum_univ_two]
    norm_num
  all_goals
    intro x hx
    have h := (mem_simplex_iff.1 hx).2
    simp only [Fin.sum_univ_two] at h
    simp [payoff_eq_sum, Fin.sum_univ_two]
    linarith

/-- In the one-column game `!![1; 0]`, the row player maximizing the payoff plays the first row
and gets the value `1`. -/
theorem iSup_iInf_payoff_oneColumn :
    ⨆ x : simplex (Fin 2), ⨅ y : simplex (Fin 1), (!![1; 0] : Matrix _ _ ℝ).payoff x y = 1 := by
  rw [iSup_iInf_payoff_eq_payoff _ (single_mem_simplex 0) (single_mem_simplex 0)]
  · simp
  · intro x hx
    obtain ⟨h0, h1⟩ := mem_simplex_iff.1 hx
    simp only [Fin.sum_univ_two] at h1
    simp [payoff_eq_sum, Fin.sum_univ_two]
    linarith [h0 1]
  · intro y hy
    have h := (mem_simplex_iff.1 hy).2
    rw [Fin.sum_univ_one] at h
    simp [payoff_eq_sum, Fin.sum_univ_two, h]

/-- In the one-column game `!![1; 0]`, the second row gives a saddle point in the orientation of
`IsSaddlePointOn`, where the row strategy minimizes; its payoff is `0`. -/
theorem isSaddlePointOn_payoff_oneColumn :
    IsSaddlePointOn (simplex (Fin 2)) (simplex (Fin 1)) (!![1; 0] : Matrix _ _ ℝ).payoff
      (Pi.single 1 1) (Pi.single 0 1) := by
  intro x hx y _
  simpa [payoff_eq_sum, Fin.sum_univ_two] using (mem_simplex_iff.1 hx).1 0

end TauCeti
