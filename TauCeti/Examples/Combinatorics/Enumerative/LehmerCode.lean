/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Enumerative.LehmerCode

/-!
# Regression examples: Lehmer codes and inversion tables

The permutation `2 0 1` of `Fin 3` (Stanley's `3 1 2`) is `swap 0 1 * swap 0 2`. Its Lehmer code
is `(2, 0, 0)` and its inversion table `(1, 1, 0)`; the two differ, so the inverse in the
definition of the inversion table matters. Both sum to its two inversions. The permutation
`1 3 0 2` of `Fin 4` (Stanley's `2 4 1 3`) has Lehmer code `(1, 2, 0, 0)`, inversion table
`(2, 0, 1, 0)` and three inversions. The word `1 1 0` has two inversions: equal letters never form
one. The sequences `a` with `a i < 3 - i` are the `6 = 3!` points of `{0, 1, 2} × {0, 1} × {0}`.
-/

open Equiv Finset TauCeti

-- The Lehmer code of `2 0 1` is `(2, 0, 0)`.
example : lehmerCode ⇑(swap 0 1 * swap 0 2 : Perm (Fin 3)) = ![2, 0, 0] := by
  funext i
  rw [lehmerCode_apply]
  fin_cases i <;> decide

-- The inversion table of `2 0 1` is `(1, 1, 0)`.
example : (swap 0 1 * swap 0 2 : Perm (Fin 3)).inversionTable = ![1, 1, 0] := by
  funext i
  rw [Perm.inversionTable_apply]
  fin_cases i <;> decide

-- The permutation `2 0 1` has two inversions, the sum of its inversion table.
example : #(univ.inversions ⇑(swap 0 1 * swap 0 2 : Perm (Fin 3))) = 2 := by
  rw [Perm.card_univ_inversions_eq_sum_inversionTable, Fin.sum_univ_three]
  simp only [Perm.inversionTable_apply]
  decide

-- The Lehmer code of `1 3 0 2` is `(1, 2, 0, 0)`.
example : lehmerCode (![1, 3, 0, 2] : Fin 4 → Fin 4) = ![1, 2, 0, 0] := by
  funext i
  rw [lehmerCode_apply]
  fin_cases i <;> decide

-- The word `1 3 0 2` has three inversions.
example : #(univ.inversions (![1, 3, 0, 2] : Fin 4 → Fin 4)) = 3 := by
  rw [card_univ_inversions_eq_sum_lehmerCode, Fin.sum_univ_four]
  simp only [lehmerCode_apply]
  decide

-- The word `1 1 0` has two inversions; the pair of equal letters is not one.
example : #(univ.inversions (![1, 1, 0] : Fin 3 → ℕ)) = 2 := by
  rw [card_univ_inversions_eq_sum_lehmerCode, Fin.sum_univ_three]
  simp only [lehmerCode_apply]
  decide

-- There are `3! = 6` sequences `a` with `a i < 3 - i`, one for each permutation of `Fin 3`.
example : Fintype.card ((i : Fin 3) → Fin (3 - i)) = 6 := by
  rw [← Fintype.card_congr (Perm.lehmerCodeEquiv (n := 3)), Fintype.card_perm, Fintype.card_fin]
  rfl
