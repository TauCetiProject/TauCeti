/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Rotate
public import Mathlib.Data.ZMod.Basic

/-!
# Rotating the list of values of a function on `ZMod n`

A function `F` on `ZMod n` has the list of values `F 0, F 1, …, F (n - 1)`. Rotating this list by
`k` gives the list of values of the translate `x ↦ F (k + x)`. So for `n ≠ 0` the lists of two
functions are rotations of each other exactly when the functions are translates of each other.

The counterpart for functions on `Fin n` and the permutation `finRotate n` is
`List.ofFn_comp_finRotate_pow` in `TauCeti.Data.List.Rotate.Basic`.

## Main results

* `List.rotate_ofFn_natCast`: the list of values of `F`, rotated by `k`.
* `List.isRotated_ofFn_natCast_iff`: when two lists of values are rotations of each other.
-/

public section

namespace List

variable {α : Type*} {n : ℕ}

/-- Rotating the list of values of a function on `ZMod n` by `k` gives the list of values of its
translate by `k`. -/
theorem rotate_ofFn_natCast (F : ZMod n → α) (k : ℕ) :
    (ofFn fun i : Fin n ↦ F (i : ℕ)).rotate k = ofFn fun i : Fin n ↦ F (k + (i : ℕ)) := by
  refine ext_getElem (by simp) fun i _ _ ↦ ?_
  simp [getElem_rotate, add_comm]

/-- For `n ≠ 0`, the lists of values of two functions on `ZMod n` are rotations of each other
exactly when the functions are translates of each other. -/
theorem isRotated_ofFn_natCast_iff [NeZero n] {F F' : ZMod n → α} :
    (ofFn fun i : Fin n ↦ F (i : ℕ)) ~r (ofFn fun i : Fin n ↦ F' (i : ℕ)) ↔
      ∃ k : ZMod n, (fun x ↦ F (k + x)) = F' := by
  constructor
  · rintro ⟨k, hk⟩
    rw [rotate_ofFn_natCast] at hk
    refine ⟨k, funext fun x ↦ ?_⟩
    simpa using congrFun (ofFn_injective hk) ⟨x.val, x.val_lt⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k.val, by simp [rotate_ofFn_natCast]⟩

end List
