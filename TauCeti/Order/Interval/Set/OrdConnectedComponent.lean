/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Interval.Set.OrdConnectedComponent

/-!
# The order-connected components of a set

In a linear order, the order-connected components of a set `s`, that is, the sets
`Set.ordConnectedComponent s x` for `x ∈ s`, partition `s`. A union of finitely many order-connected
sets has finitely many components. Hence a finite union of intervals, which may overlap, is also a
finite union of pairwise disjoint intervals.

## Main results

* `Set.sUnion_ordConnectedComponent_image` and
  `Set.pairwiseDisjoint_ordConnectedComponent_image`: the components partition the set.
* `Set.finite_ordConnectedComponent_image_iUnion`: a finite union of order-connected sets has
  finitely many components.
-/

public section

namespace Set

variable {α : Type*} [LinearOrder α]

/-- A set is the union of its order-connected components. -/
theorem sUnion_ordConnectedComponent_image (s : Set α) :
    ⋃₀ (ordConnectedComponent s '' s) = s := by
  refine subset_antisymm (sUnion_subset ?_) fun x hx ↦
    ⟨_, mem_image_of_mem _ hx, self_mem_ordConnectedComponent.2 hx⟩
  rintro _ ⟨x, -, rfl⟩
  exact ordConnectedComponent_subset

/-- Two order-connected components of a set are equal or disjoint. -/
theorem pairwiseDisjoint_ordConnectedComponent_image (s : Set α) :
    (ordConnectedComponent s '' s).PairwiseDisjoint id := by
  rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hxy
  refine Set.disjoint_left.2 fun z hzx hzy ↦ hxy ?_
  rw [ordConnectedComponent_eq (mem_ordConnectedComponent.1 hzx),
    ordConnectedComponent_eq (mem_ordConnectedComponent.1 hzy)]

/-- The union of finitely many order-connected sets has finitely many order-connected
components. -/
theorem finite_ordConnectedComponent_image_iUnion {ι : Sort*} [Finite ι] {s : ι → Set α}
    (hs : ∀ i, (s i).OrdConnected) :
    (ordConnectedComponent (⋃ i, s i) '' ⋃ i, s i).Finite := by
  rw [image_iUnion]
  refine Set.finite_iUnion fun i ↦ Set.Subsingleton.finite ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact ordConnectedComponent_eq (((hs i).uIcc_subset hx hy).trans (subset_iUnion s i))

end Set
