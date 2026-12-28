/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Basic

/-!
# Domain of a partial inverse

The partial inverse selects a preimage on the range and returns none elsewhere.
-/

public section

namespace Function

/-- The partial inverse is undefined exactly outside the range, even without injectivity. -/
theorem partialInv_eq_none {α β : Type*} {f : α → β} {b : β} :
    partialInv f b = none ↔ b ∉ Set.range f := by
  simp [partialInv, Set.mem_range]

end Function
