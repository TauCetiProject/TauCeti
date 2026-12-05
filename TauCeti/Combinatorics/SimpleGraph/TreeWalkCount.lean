/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.ModEq

/-!
# Support of regular tree walk counts

`TauCeti.regularTreeWalkCount` counts walks in the rooted regular tree by length and final height.
The recurrence uses only the numbers of choices toward and away from the root, without
constructing a `SimpleGraph`. The count vanishes above the length and at heights of the wrong
parity, since each step changes the height by one. Parity is expressed using `Nat.ModEq`.
-/

public section

namespace TauCeti

/-- `regularTreeWalkCount d ℓ h` counts the length-`ℓ` walks from the root ending at distance `h` in
a `d`-regular tree, summed over all vertices at that distance. A step away from the root has
`d` choices at the root and `d - 1` choices elsewhere; a step toward the root has one choice at
positive height. At `h = 0` these are the closed-walk numbers of McKay, _The expected eigenvalue
distribution of a large regular graph_, Lemma 2.1. -/
def regularTreeWalkCount (d : ℕ) : ℕ → ℕ → ℕ
  | 0, h => if h = 0 then 1 else 0
  | ℓ + 1, 0 => regularTreeWalkCount d ℓ 1
  | ℓ + 1, h + 1 =>
    (if h = 0 then d else d - 1) * regularTreeWalkCount d ℓ h + regularTreeWalkCount d ℓ (h + 2)

/-- The empty walk stays at the root, so its final height is `0`. -/
@[simp] theorem regularTreeWalkCount_zero_left (d h : ℕ) :
    regularTreeWalkCount d 0 h = if h = 0 then 1 else 0 := (rfl)

/-- A nonempty walk ending at the root must take its last step from height `1`. -/
@[simp] theorem regularTreeWalkCount_succ_zero (d ℓ : ℕ) :
    regularTreeWalkCount d (ℓ + 1) 0 = regularTreeWalkCount d ℓ 1 := (rfl)

/-- A final step to height `h + 1` is either a step from height `h`, with the appropriate
number of choices away from the root, or the unique step toward the root from height `h + 2`. -/
@[simp] theorem regularTreeWalkCount_succ_succ (d ℓ h : ℕ) :
    regularTreeWalkCount d (ℓ + 1) (h + 1) =
      (if h = 0 then d else d - 1) * regularTreeWalkCount d ℓ h +
        regularTreeWalkCount d ℓ (h + 2) := (rfl)

/-- No walk of length `ℓ` reaches height `h` when `ℓ < h`. -/
theorem regularTreeWalkCount_eq_zero_of_height_gt (d : ℕ) {ℓ h : ℕ} (hlt : ℓ < h) :
    regularTreeWalkCount d ℓ h = 0 := by
  induction ℓ generalizing h with
  | zero =>
    simp only [regularTreeWalkCount_zero_left, ite_eq_right (Nat.ne_of_gt hlt)]
  | succ ℓ ih =>
    cases h with
    | zero => exact (Nat.not_lt_zero _ hlt).elim
    | succ h =>
      have hlo : ℓ < h := Nat.lt_of_succ_lt_succ hlt
      have hhi : ℓ < h + 2 := by omega
      simp only [regularTreeWalkCount_succ_succ, ih hlo, ih hhi, mul_zero, zero_add]

/-- No walk of length `ℓ` reaches height `h` when `ℓ` and `h` have different parity. -/
theorem regularTreeWalkCount_eq_zero_of_not_modEq (d : ℕ) {ℓ h : ℕ} (hpar : ¬ ℓ ≡ h [MOD 2]) :
    regularTreeWalkCount d ℓ h = 0 := by
  induction ℓ generalizing h with
  | zero =>
    have hne : h ≠ 0 := by
      intro heq
      subst h
      exact hpar rfl
    simp only [regularTreeWalkCount_zero_left, ite_eq_right hne]
  | succ ℓ ih =>
    cases h with
    | zero =>
      have hprev : ¬ ℓ ≡ 1 [MOD 2] :=
        fun heq => hpar ((heq.add_right 1).trans Nat.modulus_modEq_zero)
      simp only [regularTreeWalkCount_succ_zero, ih hprev]
    | succ h =>
      have hlo : ¬ ℓ ≡ h [MOD 2] := fun heq => hpar (heq.add_right 1)
      have hhi : ¬ ℓ ≡ h + 2 [MOD 2] := fun heq => hlo (Nat.modEq_add_modulus_iff.mp heq)
      simp only [regularTreeWalkCount_succ_succ, ih hlo, ih hhi, mul_zero, zero_add]

end TauCeti
