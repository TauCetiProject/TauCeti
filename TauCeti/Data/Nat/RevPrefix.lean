/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Function.Basic

/-!
# Reversing an initial segment of `ℕ`

`Nat.revPrefix n` is the reindexing of `ℕ` that reverses the indices `0, …, n - 1` and fixes
every index `i ≥ n`. It is an involution, so precomposing a sequence with it, which gives
`Nat.reversePrefix n w`, reverses the order of its first `n` entries and keeps the others; this is
how the order of the first `n` steps of a random walk is reversed.

## Main declarations

* `Nat.revPrefix`: the reversal of the indices below `n`.
* `Nat.revPrefix_involutive`, `Nat.revPrefix_injective`: it is an involution, hence injective.
* `Nat.reversePrefix`: a sequence with its first `n` entries in reverse order.
-/

public section

namespace Nat

/-- The reindexing of `ℕ` that reverses the indices `0, …, n - 1` and fixes every `i ≥ n`. -/
def revPrefix (n i : ℕ) : ℕ :=
  if i < n then n - 1 - i else i

@[simp]
theorem revPrefix_of_lt {n i : ℕ} (hi : i < n) : n.revPrefix i = n - 1 - i :=
  ite_eq_left hi

@[simp]
theorem revPrefix_of_le {n i : ℕ} (hi : n ≤ i) : n.revPrefix i = i :=
  ite_eq_right (Nat.not_lt.mpr hi)

theorem revPrefix_involutive (n : ℕ) : Function.Involutive n.revPrefix := by
  intro i
  rcases Nat.lt_or_ge i n with hi | hi
  · rw [revPrefix_of_lt hi, revPrefix_of_lt (by omega)]
    omega
  · rw [revPrefix_of_le hi, revPrefix_of_le hi]

@[simp]
theorem revPrefix_revPrefix (n i : ℕ) : n.revPrefix (n.revPrefix i) = i :=
  revPrefix_involutive n i

theorem revPrefix_injective (n : ℕ) : Function.Injective n.revPrefix :=
  (revPrefix_involutive n).injective

/-- The sequence `w` with its first `n` entries in reverse order. -/
def reversePrefix {α : Type*} (n : ℕ) (w : ℕ → α) : ℕ → α :=
  fun i ↦ w (n.revPrefix i)

theorem reversePrefix_apply {α : Type*} (n : ℕ) (w : ℕ → α) (i : ℕ) :
    n.reversePrefix w i = w (n.revPrefix i) :=
  (rfl)

@[simp]
theorem reversePrefix_apply_of_lt {α : Type*} {n i : ℕ} (hi : i < n) (w : ℕ → α) :
    n.reversePrefix w i = w (n - 1 - i) := by
  rw [reversePrefix_apply, revPrefix_of_lt hi]

@[simp]
theorem reversePrefix_apply_of_le {α : Type*} {n i : ℕ} (hi : n ≤ i) (w : ℕ → α) :
    n.reversePrefix w i = w i := by
  rw [reversePrefix_apply, revPrefix_of_le hi]

@[simp]
theorem reversePrefix_reversePrefix {α : Type*} (n : ℕ) (w : ℕ → α) :
    n.reversePrefix (n.reversePrefix w) = w :=
  funext fun i ↦ by simp only [reversePrefix_apply, revPrefix_revPrefix]

end Nat
