/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.BoolIndicator

/-!
# Boolean indicators of preimages
-/

public section

namespace Set

variable {X : Type*}

/-- The Boolean indicator of a preimage is the original indicator composed with the map. -/
theorem boolIndicator_preimage {Y : Type*} (f : X → Y) (s : Set Y) :
    (f ⁻¹' s).boolIndicator = s.boolIndicator ∘ f := rfl

end Set
