/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
public import TauCeti.Logic.Equiv.BitFlip

/-!
# The OR, AND and parity functions

This file defines the OR, AND and parity functions on `n` Boolean variables.

## Main definitions

* `orFn n`: the OR function on `n` variables.
* `andFn n`: the AND function on `n` variables.
* `parityFn n`: parity of the number of true bits.

## Main statements

* `orFn_eq_true_iff`: the value of `orFn n` is `true` if and only if some variable is `true`.
* `andFn_eq_true_iff`: the value of `andFn n` is `true` if and only if each variable is `true`.
* `parityFn_eq_true_iff`, `parityFn_eq_false_iff`: parity detects odd and even true-bit counts.
* `parityFn_bitFlip`: flipping one bit negates parity.
-/

public section

namespace TauCeti

variable {n : ℕ} {x : Fin n → Bool}

variable (n) in
/-- The OR function on `n` variables: its value is `true` if and only if some variable is
`true`. -/
def orFn (x : Fin n → Bool) : Bool :=
  decide (∃ i, x i = true)

/-- The value of `orFn n` at `x` is `true` if and only if some variable is `true`. -/
@[simp]
theorem orFn_eq_true_iff : orFn n x = true ↔ ∃ i, x i = true :=
  decide_eq_true_iff

/-- The value of `orFn n` at `x` is `false` if and only if each variable is `false`. -/
@[simp]
theorem orFn_eq_false_iff : orFn n x = false ↔ ∀ i, x i = false := by
  simp only [← Bool.not_eq_true, orFn_eq_true_iff, not_exists]

variable (n) in
/-- The AND function on `n` variables: its value is `true` if and only if each variable is
`true`. -/
def andFn (x : Fin n → Bool) : Bool :=
  decide (∀ i, x i = true)

/-- The value of `andFn n` at `x` is `true` if and only if each variable is `true`. -/
@[simp]
theorem andFn_eq_true_iff : andFn n x = true ↔ ∀ i, x i = true :=
  decide_eq_true_iff

/-- The value of `andFn n` at `x` is `false` if and only if some variable is `false`. -/
@[simp]
theorem andFn_eq_false_iff : andFn n x = false ↔ ∃ i, x i = false := by
  simp only [← Bool.not_eq_true, andFn_eq_true_iff, not_forall]

open Finset in
variable (n) in
/-- The parity function is true precisely on assignments with an odd number of true bits. -/
def parityFn (x : Fin n → Bool) : Bool :=
  decide (Odd (Finset.univ.filter (fun i ↦ x i = true)).card)

open Finset in
/-- The parity of an assignment is the oddness of its number of true bits. -/
theorem parityFn_eq_decide :
    parityFn n x = decide (Odd (Finset.univ.filter (fun i ↦ x i = true)).card) := by
  simp [parityFn]

/-- Parity is true exactly when the number of true bits is odd. -/
@[simp]
theorem parityFn_eq_true_iff :
    parityFn n x = true ↔ Odd (Finset.univ.filter (fun i ↦ x i = true)).card := by
  rw [parityFn_eq_decide, decide_eq_true_iff]

/-- Parity is false exactly when the number of true bits is even. -/
@[simp]
theorem parityFn_eq_false_iff :
    parityFn n x = false ↔ Even (Finset.univ.filter (fun i ↦ x i = true)).card := by
  rw [parityFn_eq_decide, decide_eq_false_iff_not, Nat.not_odd_iff_even]

open Finset in
/-- Flipping any bit negates the parity of the assignment. -/
@[simp]
theorem parityFn_bitFlip (i : Fin n) (x : Fin n → Bool) :
    parityFn n (bitFlip i x) = !(parityFn n x) := by
  have hcomm : (fun j ↦ !(bitFlip i x j)) = bitFlip i (fun j ↦ !x j) := by
    simp only [bitFlip_apply]
    exact Function.comp_update Bool.not x i (!x i)
  cases hxi : x i
  · have h := card_false_bitFlip_of_true i (x := fun j ↦ !x j) (by simp [hxi])
    rw [← hcomm] at h
    have hc : #{j | bitFlip i x j = true} = #{j | x j = true} + 1 := by
      simpa using h
    simp only [parityFn_eq_decide, hc, Nat.odd_add_one, decide_not]
  · have h := card_false_bitFlip_add_one_of_false i (x := fun j ↦ !x j) (by simp [hxi])
    rw [← hcomm] at h
    have hc : #{j | bitFlip i x j = true} + 1 = #{j | x j = true} := by
      simpa using h
    simp only [parityFn_eq_decide, ← hc, Nat.odd_add_one, decide_not, Bool.not_not]

end TauCeti
