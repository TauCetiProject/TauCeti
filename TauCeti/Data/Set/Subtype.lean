/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Image

/-!
# The range of the inclusion of a complement

The complement of the range of the inclusion `Subtype.val : sᶜ → α` is `s`
(`Set.compl_range_subtypeVal_compl`). This is how a closed boundary `s` of a space is recovered
from the inclusion of the open part `sᶜ`.
-/

public section

namespace Set

/-- The complement of the range of the inclusion of `sᶜ` is `s`. -/
theorem compl_range_subtypeVal_compl {α : Type*} {s : Set α} :
    (range (Subtype.val : ↥sᶜ → α))ᶜ = s := by
  rw [Subtype.range_coe, compl_compl]

end Set
