/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Opposite
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Logic.Equiv.Basic

/-!
# Reversing words and exchanging the letters of a free group on two letters

The free group on two letters `a, b` has an anti-automorphism that reverses words and exchanges
`a` and `b`. We define it as a homomorphism to the opposite group. A word is fixed by it exactly
when it is palindromic up to exchanging its two letters, as are the words in the two-generator
presentations of the groups of two-bridge knots.

## Main definitions

* `FreeGroup.revSwap`: the anti-automorphism of the free group on two letters that reverses words
  and exchanges the letters.

## Main results

* `FreeGroup.revSwap_unop_revSwap`: it is an involution.
-/

public section

namespace FreeGroup

open MulOpposite

/-- The anti-automorphism of the free group on two letters that reverses words and exchanges the
two letters, as a homomorphism to the opposite group. -/
def revSwap : FreeGroup (Fin 2) →* (FreeGroup (Fin 2))ᵐᵒᵖ :=
  lift fun i => op (of (Equiv.swap 0 1 i))

/-- `FreeGroup.revSwap` exchanges the two letters. -/
@[simp]
theorem revSwap_of (i : Fin 2) : revSwap (of i) = op (of (Equiv.swap 0 1 i)) :=
  lift_apply_of

/-- `FreeGroup.revSwap` is an involution. -/
@[simp]
theorem revSwap_unop_revSwap (w : FreeGroup (Fin 2)) : revSwap (revSwap w).unop = op w := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i => simp
  | inv_of i _ => simp
  | mul x y hx hy => simp [hx, hy]

end FreeGroup
