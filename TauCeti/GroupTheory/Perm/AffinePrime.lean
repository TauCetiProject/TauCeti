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
# Translation cycles of prime-field affine permutations

`Equiv.Perm.fullCycleType_addRight_eq_singleton` computes the full cycle type of a nonzero
translation `Equiv.addRight b` of `ZMod q` for prime `q`. It combines
`ZMod.zmultiples_coe_unit_eq_top` with `Equiv.Perm.fullCycleType_eq_singleton_iff`.
-/

public section

namespace Equiv.Perm

/-- Over the prime field `ZMod q`, translation by a nonzero `b` has full cycle type `{q}`
(Lawrence–Venkatesh, §8.3). -/
theorem fullCycleType_addRight_eq_singleton {q : ℕ} [Fact q.Prime] {b : ZMod q} (hb : b ≠ 0) :
    (Equiv.addRight b).fullCycleType = {q} := by
  have hgen : AddSubgroup.zmultiples b = ⊤ :=
    ZMod.zmultiples_coe_unit_eq_top (Units.mk0 b hb)
  have hcycle : (Equiv.addRight b).IsCycleOn _root_.Set.univ :=
    Equiv.isCycleOn_addRight_univ_iff.mpr hgen
  exact (fullCycleType_eq_singleton_iff (Equiv.addRight b)).mpr
    ⟨⟨0, fun y => hcycle.2 (_root_.Set.mem_univ 0) (_root_.Set.mem_univ y)⟩, ZMod.card q⟩

end Equiv.Perm
