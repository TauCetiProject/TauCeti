/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fintype.Card

/-!
# Flipping one bit of a Boolean configuration

For a type `ι` with decidable equality, `TauCeti.bitFlip i` is the involution of the
configurations `ι → Bool` negating the bit at `i` and keeping the others. Flips of any two bits
commute.

## Main definitions

* `TauCeti.bitFlip i`: the involution of `ι → Bool` negating bit `i`.

## Main results

* `TauCeti.bitFlip_symm`, `TauCeti.bitFlip_mul_self`: `bitFlip i` is an involution.
* `TauCeti.commute_bitFlip`: flips of any two bits commute.
* `TauCeti.card_false_bitFlip_of_true`, `TauCeti.card_false_bitFlip_add_one_of_false`: flipping
  a bit changes the number of `false` bits by one.
-/

public section

namespace TauCeti

variable {ι : Type*} [DecidableEq ι]

/-- The involution of the configurations `ι → Bool` negating bit `i` and keeping the others. -/
def bitFlip (i : ι) : Equiv.Perm (ι → Bool) :=
  Function.Involutive.toPerm (fun x ↦ Function.update x i (!x i)) fun x ↦ by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]

/-- Applying `bitFlip i` updates the configuration at `i` by negation. -/
theorem bitFlip_apply (i : ι) (x : ι → Bool) : bitFlip i x = Function.update x i (!x i) :=
  (rfl)

/-- At `i`, `bitFlip i` negates the bit. -/
@[simp]
theorem bitFlip_apply_self (i : ι) (x : ι → Bool) : bitFlip i x i = !x i := by
  simp [bitFlip_apply]

/-- Away from `i`, `bitFlip i` leaves the bit unchanged. -/
@[simp]
theorem bitFlip_apply_of_ne {i j : ι} (h : j ≠ i) (x : ι → Bool) : bitFlip i x j = x j := by
  simp [bitFlip_apply, h]

/-- Flipping bit `i` twice returns the original configuration. -/
@[simp]
theorem bitFlip_bitFlip (i : ι) (x : ι → Bool) : bitFlip i (bitFlip i x) = x :=
  Function.Involutive.toPerm_involutive _ x

/-- `bitFlip i` is its own inverse. -/
@[simp]
theorem bitFlip_symm (i : ι) : (bitFlip i).symm = bitFlip i :=
  Function.Involutive.toPerm_symm _

/-- `bitFlip i` squares to the identity permutation. -/
@[simp]
theorem bitFlip_mul_self (i : ι) : bitFlip i * bitFlip i = 1 :=
  Equiv.ext (bitFlip_bitFlip i)

/-- Flips of any two bits commute. -/
theorem commute_bitFlip (i j : ι) : Commute (bitFlip i) (bitFlip j) := by
  refine Equiv.ext fun x ↦ funext fun k ↦ ?_
  simp only [Equiv.Perm.mul_apply]
  by_cases hki : k = i <;> by_cases hkj : k = j
  · subst hki hkj
    simp
  · subst hki
    simp [hkj]
  · subst hkj
    simp [hki]
  · simp [hki, hkj]

open Finset in
/-- Flipping bit `i` increases the number of `false` bits by one when `x i = true`. -/
theorem card_false_bitFlip_of_true [Fintype ι] (i : ι) {x : ι → Bool} (hx : x i = true) :
    #{j | bitFlip i x j = false} = #{j | x j = false} + 1 := by
  have hmem : i ∉ filter (fun j ↦ x j = false) univ := by simp [hx]
  have hset : filter (fun j ↦ bitFlip i x j = false) univ =
      insert i (filter (fun j ↦ x j = false) univ) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [hx]
    · simp [hj]
  rw [hset, card_insert_of_notMem hmem]

open Finset in
/-- Flipping bit `i` decreases the number of `false` bits by one when `x i = false`. -/
theorem card_false_bitFlip_add_one_of_false [Fintype ι] (i : ι) {x : ι → Bool}
    (hx : x i = false) :
    #{j | bitFlip i x j = false} + 1 = #{j | x j = false} := by
  simpa using (card_false_bitFlip_of_true i (x := bitFlip i x) (by simp [hx])).symm

end TauCeti
