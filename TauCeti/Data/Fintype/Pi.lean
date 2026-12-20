/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Pi

/-!
# Boxes of maps on a type with one element

On an index type with exactly one element, a map lies in the box `Fintype.piFinset t` exactly when
its value at the default index lies in the coordinate set there
(`Fintype.mem_piFinset_iff_of_unique`).

## Main results

* `Fintype.mem_piFinset_iff_of_unique`: membership in a box of maps on a type with one element.
-/

public section

namespace Fintype

/-- On an index type with exactly one element, a map lies in the box `piFinset t` exactly when its
value at the default index lies in the coordinate set there. -/
@[grind =]
theorem mem_piFinset_iff_of_unique {ι : Type*} [DecidableEq ι] [Fintype ι] [Unique ι]
    {κ : ι → Type*} {t : ∀ i, Finset (κ i)} {f : ∀ i, κ i} :
    f ∈ piFinset t ↔ f default ∈ t default := by
  simp [mem_piFinset, Unique.forall_iff]

end Fintype
