/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Ring.NegOnePow

/-!
# Powers of the inversion automorphism

In a commutative group, inversion `MulEquiv.inv G` is an automorphism of order dividing two, so
its `m`-th power in `MulAut G` raises every element to the sign `(-1)ᵐ`.

## Main results

* `MulEquiv.inv_zpow_apply`: `(MulEquiv.inv G ^ m) x = x ^ (-1)ᵐ`.
-/

public section

namespace MulEquiv

/-- The `m`-th power of the inversion automorphism of a commutative group raises every element to
the sign `(-1)ᵐ`. -/
@[simp]
theorem inv_zpow_apply {G : Type*} [DivisionCommMonoid G] (m : ℤ) (x : G) :
    (MulEquiv.inv G ^ m) x = x ^ (m.negOnePow : ℤ) := by
  induction m using Int.induction_on generalizing x with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, MulAut.mul_apply, ih, Int.negOnePow_succ, Units.val_neg, zpow_neg,
      MulEquiv.inv_apply, inv_zpow]
  | pred m ih =>
    rw [zpow_sub_one, MulAut.mul_apply, ih, Int.negOnePow_sub, Int.negOnePow_one, mul_neg,
      mul_one, Units.val_neg, zpow_neg, MulAut.inv_apply, MulEquiv.inv_symm, MulEquiv.inv_apply,
      inv_zpow]

end MulEquiv
