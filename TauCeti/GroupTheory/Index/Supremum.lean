/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index

/-!
# Index of a supremum of subgroups

A subgroup containing a subgroup of finite index has finite index (Mathlib's
`Subgroup.finiteIndex_of_le`), so `H ⊔ K` has finite index as soon as `H` or `K` does. Mathlib
registers the corresponding instance for `H ⊓ K`, which needs both; this file registers the two
for `H ⊔ K`. They let instance search supply hypotheses such as "every `G(t) ⊔ H` has finite
index", for the steps `G(t)` of a filtration, from `H` having finite index.

## Main results

* `Subgroup.finiteIndex_sup_left`, `Subgroup.finiteIndex_sup_right`: `H ⊔ K` has finite index
  when `H` or `K` does, with additive forms `AddSubgroup.finiteIndex_sup_left` and
  `AddSubgroup.finiteIndex_sup_right`.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G] (H K : Subgroup G)

/-- `H ⊔ K` has finite index when `H` does, since it contains `H`. -/
@[to_additive /-- `H ⊔ K` has finite index when `H` does, since it contains `H`. -/]
instance finiteIndex_sup_left [H.FiniteIndex] : (H ⊔ K).FiniteIndex :=
  finiteIndex_of_le le_sup_left

/-- `H ⊔ K` has finite index when `K` does, since it contains `K`. -/
@[to_additive /-- `H ⊔ K` has finite index when `K` does, since it contains `K`. -/]
instance finiteIndex_sup_right [K.FiniteIndex] : (H ⊔ K).FiniteIndex :=
  finiteIndex_of_le le_sup_right

/-- Index formula for a tower after adjoining a normal subgroup. The relative factor can
be computed inside the original upper subgroup `B`, even when `N` meets it nontrivially. -/
theorem relIndex_mul_index_sup (N : Subgroup G) [N.Normal] {A B : Subgroup G} (h : A ≤ B) :
    (N ⊔ A).relIndex B * (N ⊔ B).index = (N ⊔ A).index := by
  have heq : (N ⊔ A).relIndex B = (N ⊔ A).relIndex (N ⊔ B) := by
    calc
      _ = (A.map (QuotientGroup.mk' N)).relIndex (B.map (QuotientGroup.mk' N)) := by
        rw [← relIndex_comap, QuotientGroup.comap_map_mk']
      _ = _ := by rw [relIndex_map_map, QuotientGroup.ker_mk', sup_comm A, sup_comm B]
  rw [heq, relIndex_mul_index (sup_le_sup_left h N)]

end Subgroup
