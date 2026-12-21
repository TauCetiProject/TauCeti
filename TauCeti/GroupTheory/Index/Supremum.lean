/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index

/-!
# Finite index of a supremum of subgroups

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

end Subgroup
