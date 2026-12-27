/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset

/-!
# Double cosets in a product of two groups

A double coset `(S × S') (g, g') (T × T')` in a product of two groups is the product
`S g T × S' g' T'` of the double cosets of the two coordinates. For the product of a family of
groups see `TauCeti/GroupTheory/DoubleCoset/Pi.lean`.

## Main results

* `DoubleCoset.doubleCoset_prod`: a double coset in a product is the product of the double cosets
  of the coordinates.
-/

public section

open scoped Pointwise

namespace DoubleCoset

/-- **A double coset in a product is the product of the double cosets of the coordinates**:
`(S × S') (g, g') (T × T') = S g T × S' g' T'`. The sets are arbitrary, so this covers the double
cosets of a product of two subgroups, through `Subgroup.coe_prod`. Only a multiplication is
needed on each factor. -/
@[simp]
theorem doubleCoset_prod {α β : Type*} [Mul α] [Mul β] (g : α × β) (S T : Set α)
    (S' T' : Set β) :
    doubleCoset g (S ×ˢ S') (T ×ˢ T') = doubleCoset g.1 S T ×ˢ doubleCoset g.2 S' T' := by
  rw [doubleCoset, doubleCoset, doubleCoset, ← Set.singleton_prod_singleton,
    Set.prod_mul_prod_comm, Set.prod_mul_prod_comm]

end DoubleCoset
