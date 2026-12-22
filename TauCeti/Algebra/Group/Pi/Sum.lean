/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.NeZero

/-!
# Functions on a sum type and the constants `1` and `0`

A function `Sum.elim f g` on `α ⊕ β` is constantly `1` (or `0`) exactly when both `f` and `g` are.
In particular the function `Sum.elim 1 g`, which is `1` on the first summand, is nonzero when that
summand is nonempty. Vectors of this form are the representatives, with first coordinate `1`, of
the points of an affine chart of projective space.

## Main results

* `Sum.elim_eq_one_iff`, `Sum.elim_eq_zero_iff`: when `Sum.elim f g` is `1`, or `0`.
* `Sum.elim_one_ne_zero`: `Sum.elim 1 g` is nonzero.
-/

public section

namespace Sum

variable {α β R : Type*}

/-- `Sum.elim f g` is constantly `1` exactly when `f` and `g` are. -/
@[to_additive (attr := simp) /-- `Sum.elim f g` is zero exactly when `f` and `g` are. -/]
theorem elim_eq_one_iff [One R] {f : α → R} {g : β → R} : Sum.elim f g = 1 ↔ f = 1 ∧ g = 1 := by
  simp [funext_iff, Sum.forall]

/-- The function which is `1` on a nonempty first summand is nonzero. -/
theorem elim_one_ne_zero [Nonempty α] [Zero R] [One R] [NeZero (1 : R)] (g : β → R) :
    Sum.elim (1 : α → R) g ≠ 0 := fun h ↦
  one_ne_zero (congrFun (elim_eq_zero_iff.1 h).1 (Classical.arbitrary α))

end Sum
