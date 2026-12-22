/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Integer powers of a permutation at a periodic point

At a point of period `n` of a permutation, an integer power acts as the power reduced modulo `n`.
This is the integer-power analogue of `Function.IsPeriodicPt.iterate_mod_apply`.
-/

public section

namespace Function

/-- For a point `z` of period `n` of a permutation `T`, the integer power `T ^ m` acts on `z` as
`T ^ (m % n)`. -/
theorem IsPeriodicPt.zpow_emod_apply {X : Type*} {T : Equiv.Perm X} {n : ℕ} {z : X}
    (hz : IsPeriodicPt T n z) (m : ℤ) : (T ^ (m % n)) z = (T ^ m) z := by
  have hz' : (T ^ (n : ℤ)) z = z := by
    rw [zpow_natCast, Equiv.Perm.coe_pow]
    exact hz.eq
  conv_rhs => rw [← Int.emod_add_mul_ediv m n, zpow_add, zpow_mul, Equiv.Perm.mul_apply,
    Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hz']

end Function
