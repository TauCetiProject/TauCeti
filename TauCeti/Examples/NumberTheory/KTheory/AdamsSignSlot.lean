/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.KTheory.AdamsSignSlot

/-!
# Checks for the Adams-sign slots

The sign `1` is called positive and `-1` negative.

* At `j = 0`, the positive slot is `(0, 0)` and the negative slot is `(2, 1)`. Both have total
  degree `0`.
* At `j = -1`, the positive slot is `(2, 0)` and the negative slot is `(0, -1)`. Both have total
  degree `-2`. The twist `-1` and the total degree `-2` are negative, so this case needs integer
  degrees: in natural numbers the total degree `2 * 0 - 2` of the positive slot would be
  truncated to `0`.
* At `j = 1`, the positive slot is `(2, 2)`, so the positive sign does not always select
  cohomological degree `0`.
-/

namespace TauCeti.Examples.AdamsSignSlot

/-- At `j = 0` the positive slot is `(0, 0)`. -/
example : adamsSignSlot 0 1 = ⟨0, 0⟩ := by simp

/-- At `j = 0` the negative slot is `(2, 1)`. -/
example : adamsSignSlot 0 (-1) = ⟨2, 1⟩ := by simp

/-- At `j = 0` both slots have total degree `0`. -/
example : (adamsSignSlot 0 1).totalDegree = 0 ∧ (adamsSignSlot 0 (-1)).totalDegree = 0 := by
  simp

/-- At `j = -1` the positive slot is `(2, 0)`. -/
example : adamsSignSlot (-1) 1 = ⟨2, 0⟩ := by simp

/-- At `j = -1` the negative slot is `(0, -1)`, of negative twist. -/
example : adamsSignSlot (-1) (-1) = ⟨0, -1⟩ := by simp

/-- At `j = -1` both slots have the negative total degree `-2`. -/
example :
    (adamsSignSlot (-1) 1).totalDegree = -2 ∧ (adamsSignSlot (-1) (-1)).totalDegree = -2 := by
  simp

/-- At `j = 1` the positive slot is `(2, 2)`. -/
example : adamsSignSlot 1 1 = ⟨2, 2⟩ := by simp

/-- The positive sign does not always select cohomological degree `0`. -/
example : ¬∀ j : ℤ, (adamsSignSlot j 1).cohomologicalDegree = 0 := fun h ↦ by
  simpa using h 1

end TauCeti.Examples.AdamsSignSlot
