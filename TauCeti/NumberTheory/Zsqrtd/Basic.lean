/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.NumberTheory.Zsqrtd.Basic

/-!
# The additive group of `ℤ√d`

As an additive group `ℤ√d` is free of rank two, with basis `1` and `√d`, so it is not cyclic.

## Main results

* `Zsqrtd.not_isAddCyclic`: `ℤ√d` is not an additively cyclic group.
-/

public section

namespace Zsqrtd

/-- **`ℤ√d` is not a cyclic group.** As an additive group `ℤ√d` is free of rank two, with basis
`1` and `√d`. -/
theorem not_isAddCyclic {d : ℤ} : ¬IsAddCyclic (ℤ√d) := by
  intro h
  -- `1 = a • g` and `√d = b • g` for a generator `g` give `b • 1 = a • √d`, whose imaginary part
  -- forces `a = 0`, and then `1 = 0 • g = 0`
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := ℤ√d)
  obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg 1)
  obtain ⟨b, hb⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg sqrtd)
  have hab : b • (1 : ℤ√d) = a • sqrtd := by
    rw [← ha, ← hb, smul_smul, smul_smul, mul_comm]
  have him : 0 = a := by simpa using congrArg im hab
  rw [← him, zero_smul] at ha
  exact zero_ne_one ha

end Zsqrtd
