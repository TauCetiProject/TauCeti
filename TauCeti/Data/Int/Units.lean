/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Products of integer units

## Main results

* `Int.units_mul_eq_one_iff`: the product of two signs is `1` exactly when both or neither of them
  are `1`.
-/

public section

namespace Int

/-- The product of two signs is `1` exactly when both or neither of them are `1`. -/
theorem units_mul_eq_one_iff {s t : ℤˣ} : s * t = 1 ↔ (s = 1 ↔ t = 1) := by
  revert s t
  decide

end Int
