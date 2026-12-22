/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.GroupTheory.Perm.Partition
import TauCeti.Data.ZMod.Units

/-!
# Affine cycle types: unit translations and the prime-field case

`Equiv.Perm.fullCycleType_addRight_eq_singleton_of_isUnit` says that translation by a unit of
`ZMod n` for nonzero `n` has full cycle type `{n}`.
For prime `q`, `Equiv.Perm.fullCycleType_addRight_eq_singleton` gives the nonzero-translation
case of the cycle-type classification of `Aff(q)` used to distinguish monodromy cycle types
in Lawrence–Venkatesh, §8.3. The identity and affine maps with nontrivial linear part are
not treated here.
-/

public section

namespace Equiv.Perm

/-- For nonzero `n`, translation by a unit `b` of `ZMod n` has full cycle type `{n}`. -/
theorem fullCycleType_addRight_eq_singleton_of_isUnit {n : ℕ} [NeZero n] {b : ZMod n}
    (hb : IsUnit b) : (Equiv.addRight b).fullCycleType = {n} := by
  obtain ⟨u, rfl⟩ := hb
  simpa only [ZMod.card] using
    fullCycleType_addRight_eq_singleton_of_zmultiples_eq_top (ZMod.zmultiples_coe_unit_eq_top u)

/-- Over the prime field `ZMod q`, translation by a nonzero `b` has full cycle type `{q}`
(Lawrence–Venkatesh, §8.3). -/
theorem fullCycleType_addRight_eq_singleton {q : ℕ} [Fact q.Prime] {b : ZMod q} (hb : b ≠ 0) :
    (Equiv.addRight b).fullCycleType = {q} :=
  fullCycleType_addRight_eq_singleton_of_isUnit (isUnit_iff_ne_zero.mpr hb)

end Equiv.Perm
