/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Successor transitions of sequence functors

A transition ending at `n + 1` splits into the transition to `n` and the last arrow.
-/

public section

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] {X : ℕ → C}

/-- Split a transition of `Functor.ofSequence` at its last arrow. -/
theorem ofSequence_map_homOfLE_le_succ (f : ∀ n, X n ⟶ X (n + 1)) {i n : ℕ} (h : i ≤ n) :
    (ofSequence f).map (homOfLE (h.trans (Nat.le_succ n))) =
      (ofSequence f).map (homOfLE h) ≫ f n := by
  rw [← homOfLE_comp h (Nat.le_succ n), Functor.map_comp, ofSequence_map_homOfLE_succ]

end CategoryTheory.Functor
