/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Fin.Basic

/-!
# The increasing map that omits two consecutive points

For `a : Fin (k + 1)`, the map `Fin.skipPair a : Fin k → Fin (k + 2)` is the increasing map whose
range consists of the points other than `a` and `a + 1`. It is the composite of two maps
`Fin.succAbove`.
-/

public section

namespace Fin

variable {k : ℕ}

/-- The points of `Fin (k + 2)` other than `a` and `a + 1`, in order. The definition is
exposed so that maps built from it can be evaluated by `decide`. -/
@[expose]
def skipPair (a : Fin (k + 1)) (i : Fin k) : Fin (k + 2) :=
  a.castSucc.succAbove (a.succAbove i)

theorem skipPair_def (a : Fin (k + 1)) (i : Fin k) :
    skipPair a i = a.castSucc.succAbove (a.succAbove i) := (rfl)

/-- `Fin.skipPair a` fixes the points before `a` and moves the others up by two. -/
theorem val_skipPair (a : Fin (k + 1)) (i : Fin k) :
    (skipPair a i : ℕ) = if (i : ℕ) < a then (i : ℕ) else (i : ℕ) + 2 := by
  rw [skipPair_def]
  split_ifs with h
  · have h' : i.castSucc < a := by rw [lt_def, val_castSucc]; exact h
    rw [succAbove_of_castSucc_lt a i h', succAbove_of_castSucc_lt a.castSucc i.castSucc
      (by simpa only [lt_def, val_castSucc] using h)]
    simp
  · have h' : a ≤ i.castSucc := by rw [le_def, val_castSucc]; omega
    rw [succAbove_of_le_castSucc a i h', succAbove_of_le_castSucc a.castSucc i.succ
      (by simp only [le_def, val_castSucc, val_succ]; omega)]
    simp

theorem strictMono_skipPair (a : Fin (k + 1)) : StrictMono (skipPair a) :=
  (strictMono_succAbove a.castSucc).comp (strictMono_succAbove a)

@[simp]
theorem skipPair_lt_skipPair_iff {a : Fin (k + 1)} {i j : Fin k} :
    skipPair a i < skipPair a j ↔ i < j :=
  (strictMono_skipPair a).lt_iff_lt

@[simp]
theorem skipPair_ne_castSucc (a : Fin (k + 1)) (i : Fin k) : skipPair a i ≠ a.castSucc :=
  succAbove_ne a.castSucc _

@[simp]
theorem skipPair_ne_succ (a : Fin (k + 1)) (i : Fin k) : skipPair a i ≠ a.succ := by
  rw [skipPair_def, ← succAbove_of_le_castSucc a.castSucc a le_rfl]
  exact succAbove_right_injective.ne (succAbove_ne a i)

/-- Every point other than `a` and `a + 1` is a value of `Fin.skipPair a`. -/
theorem exists_skipPair_eq (a : Fin (k + 1)) {j : Fin (k + 2)} (h₁ : j ≠ a.castSucc)
    (h₂ : j ≠ a.succ) : ∃ i, skipPair a i = j := by
  obtain ⟨j', rfl⟩ := exists_succAbove_eq h₁
  obtain ⟨i, rfl⟩ := exists_succAbove_eq (x := j') (y := a) fun h =>
    h₂ (by rw [h, succAbove_of_le_castSucc a.castSucc a le_rfl])
  exact ⟨i, rfl⟩

end Fin
