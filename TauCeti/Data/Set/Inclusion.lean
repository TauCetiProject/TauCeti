/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Inclusion
import Mathlib.Data.Set.Image

/-!
# Inclusions into unions of sets

The ranges of the two inclusions into a union cover the union, as expressed by
`Set.range_inclusion_union_range_inclusion`.
-/

public section

namespace Set

/-- The inclusions of `S` and `T` into `S ∪ T` have ranges covering `S ∪ T`. -/
theorem range_inclusion_union_range_inclusion {X : Type*} (S T : Set X) :
    range (inclusion (subset_union_left : S ⊆ S ∪ T)) ∪
      range (inclusion (subset_union_right : T ⊆ S ∪ T)) = univ := by
  rw [range_inclusion, range_inclusion]
  exact eq_univ_of_forall fun z ↦ z.property

end Set
