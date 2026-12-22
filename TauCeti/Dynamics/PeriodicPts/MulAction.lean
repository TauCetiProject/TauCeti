/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Integer powers of a group element at a periodic point

If `a` is a point of period `n` of the action of a group element `g`, then an integer power
`g ^ m` acts on `a` as the power reduced modulo `n`. This is the integer-power analogue of
`Function.IsPeriodicPt.iterate_mod_apply`; unlike `MulAction.zpow_mod_period_smul`, `n` is any
period of `a`, not necessarily the minimal one.
-/

public section

namespace Function

/-- If `a` is a point of period `n` of the action of `g`, then `g ^ m` acts on `a` as
`g ^ (m % n)`. -/
@[to_additive /-- If `a` is a point of period `n` of the action of `g`, then `m • g` acts on `a`
as `(m % n) • g`. -/]
theorem IsPeriodicPt.zpow_emod_smul {G α : Type*} [Group G] [MulAction G α] {g : G} {n : ℕ}
    {a : α} (h : IsPeriodicPt (g • ·) n a) (m : ℤ) : g ^ (m % n) • a = g ^ m • a := by
  have hdvd : (MulAction.period g a : ℤ) ∣ n := Int.natCast_dvd_natCast.2 <|
    MulAction.pow_smul_eq_iff_period_dvd.1 (MulAction.isPeriodicPt_smul_iff.1 h)
  rw [← MulAction.zpow_mod_period_smul m, ← MulAction.zpow_mod_period_smul (m % n),
    Int.emod_emod_of_dvd m hdvd]

end Function
