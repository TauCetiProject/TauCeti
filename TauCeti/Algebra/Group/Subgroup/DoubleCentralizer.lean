/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Double centralizers in groups

The double centralizer of a set of pairwise commuting elements of a group, in particular of a single
element, is commutative. Mathlib has this for the centralizers as sets
(`Set.centralizer_centralizer_comm_of_comm`). This file states it for the centralizers as subgroups.

## Main results

* `Subgroup.commute_of_mem_centralizer_centralizer`: elements of the double centralizer of a set of
  pairwise commuting elements commute.
-/

public section

namespace Subgroup

/-- Two elements of the double centralizer of a set of pairwise commuting elements commute. -/
theorem commute_of_mem_centralizer_centralizer {G : Type*} [Group G] {s : Set G}
    (hs : s.Pairwise Commute) {a b : G} (ha : a ∈ centralizer (centralizer s : Set G))
    (hb : b ∈ centralizer (centralizer s : Set G)) : Commute a b :=
  Set.centralizer_centralizer_comm_of_comm hs a ha b hb

end Subgroup
