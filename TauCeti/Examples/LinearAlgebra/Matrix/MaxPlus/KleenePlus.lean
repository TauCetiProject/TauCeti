/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MaxPlus.KleenePlus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Two Kleene-plus examples

The two-vertex swap has nonpositive closed walks and an everywhere-finite Kleene plus,
although each individual power has an entry `⊥`. A single positive loop shows why the
closed-walk sign hypothesis is necessary: the second power already exceeds the Kleene plus.
-/

public section

namespace TauCeti.MaxPlus.Examples

open Matrix Finset

/-- The two-vertex swap, with weight zero in each direction and no loops. -/
def swap : Matrix (Fin 2) (Fin 2) (WithBot ℝ) :=
  of fun i j ↦ if i = j then ⊥ else 0

@[simp]
theorem swap_apply (i j : Fin 2) : swap i j = if i = j then ⊥ else 0 :=
  (rfl)

/-- Two steps of the swap give the max-plus identity. -/
theorem mpMul_swap_swap : mpMul swap swap = mpOne := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mpMul_apply, swap_apply, mpOne_apply, Finset.univ_fin2]

/-- The swap powers alternate between the max-plus identity and the swap. -/
theorem mpPow_swap (k : ℕ) : mpPow swap k = if Even k then mpOne else swap := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mpPow_succ, ih]
    by_cases hk : Even k <;> simp [hk, Nat.even_add_one, mpMul_swap_swap]

/-- Every positive-length closed walk in the swap has nonpositive weight. -/
theorem mpPow_swap_apply_self_nonpos (k : ℕ) (i : Fin 2) : mpPow swap (k + 1) i i ≤ 0 := by
  rw [mpPow_swap]
  split_ifs <;> simp [swap_apply]

/-- The Kleene plus of the swap has every entry equal to zero. -/
@[simp]
theorem kleenePlus_swap (i j : Fin 2) : kleenePlus swap i j = 0 := by
  have hI : Icc 1 (Fintype.card (Fin 2)) = {1, 2} := by decide
  rw [kleenePlus_apply, hI]
  fin_cases i <;> fin_cases j <;>
    norm_num [mpPow_swap, mpOne_apply, swap_apply]

/-- Every individual swap power has an entry `⊥`, despite its everywhere-finite Kleene plus. -/
theorem exists_mpPow_swap_eq_bot (k : ℕ) : ∃ i j, mpPow swap k i j = ⊥ := by
  rw [mpPow_swap]
  split_ifs
  · exact ⟨0, 1, by simp⟩
  · exact ⟨0, 0, by simp⟩

/-- The one-vertex matrix with a loop of weight three. -/
def positiveLoop : Matrix (Fin 1) (Fin 1) (WithBot ℝ) :=
  of fun _ _ ↦ 3

@[simp]
theorem positiveLoop_apply (i j : Fin 1) : positiveLoop i j = 3 :=
  (rfl)

/-- With a positive closed walk, the second power can exceed the Kleene plus. -/
theorem kleenePlus_positiveLoop_lt_mpPow_two :
    kleenePlus positiveLoop 0 0 < mpPow positiveLoop 2 0 0 := by
  have hI : Icc 1 (Fintype.card (Fin 1)) = {1} := by decide
  rw [kleenePlus_apply, hI]
  norm_num [mpPow_succ, mpMul_apply, positiveLoop_apply]
  exact WithBot.coe_lt_coe.mpr (by norm_num : (3 : ℝ) < 6)

end TauCeti.MaxPlus.Examples
