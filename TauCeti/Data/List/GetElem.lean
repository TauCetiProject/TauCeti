/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Basic

/-!
# Optional list lookup

Optional lookups realize position-wise choices in a bounded list when permission to leave a
position blank propagates to each later position. Whenever a list has an entry at index `j`,
it also has an entry at every index `i ≤ j` (`List.exists_getElem?_of_le`).
-/

public section

namespace List

/-- If a list has an entry at index `j`, then it has an entry at every index `i ≤ j`. -/
theorem exists_getElem?_of_le {α : Type*} {l : List α} {i j : ℕ} {a : α}
    (hij : i ≤ j) (hj : l[j]? = some a) : ∃ b, l[i]? = some b :=
  ⟨_, getElem?_eq_getElem (Nat.lt_of_le_of_lt hij (getElem?_eq_some_iff.mp hj).1)⟩

/-- A list can realize prescribed optional entries up to length `n` when each position has
an allowed value and permission to leave a position blank propagates to the next one. -/
theorem exists_getElem?_of_padded_choices {A : Type*} (R : ℕ → Option A → Prop) (n : ℕ)
    (hchoice : ∀ j < n, ∃ a, R j a)
    (hblank : ∀ j, j + 1 < n → R j none → R (j + 1) none) :
    ∃ w : List A, w.length ≤ n ∧ ∀ j < n, R j w[j]? := by
  induction n generalizing R with
  | zero => exact ⟨[], Nat.le_refl _, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ n ih =>
    classical
    by_cases h0 : R 0 none
    · refine ⟨[], Nat.zero_le _, fun j hj => ?_⟩
      have hnil (j) (hj : j < n + 1) : R j none := by
        induction j with
        | zero => exact h0
        | succ j ih => exact hblank j hj (ih (by omega))
      exact hnil j hj
    · obtain ⟨_ | a, ha⟩ := hchoice 0 (Nat.succ_pos _)
      · exact (h0 ha).elim
      obtain ⟨w, hw, hp⟩ := ih (fun j a => R (j + 1) a)
        (fun j hj => hchoice (j + 1) (by omega)) (fun j hj => hblank (j + 1) (by omega))
      refine ⟨a :: w, by simpa using hw, fun j hj => ?_⟩
      cases j
      · exact ha
      · exact hp _ (by omega)

end List
