/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Index of a supremum of subgroups

A subgroup containing a subgroup of finite index has finite index (Mathlib's
`Subgroup.finiteIndex_of_le`), so `H ⊔ K` has finite index as soon as `H` or `K` does. Mathlib
registers the corresponding instance for `H ⊓ K`, which needs both; this file registers the two
for `H ⊔ K`. They let instance search supply hypotheses such as "every `G(t) ⊔ H` has finite
index", for the steps `G(t)` of a filtration, from `H` having finite index.

For a normal subgroup `N` and `A ≤ B`, the tower formula
`[B : (N ⊔ A) ⊓ B] · [G : N ⊔ B] = [G : N ⊔ A]` computes the relative factor inside `B`.
Taking `N = G_K^u` and letting `A` and `B` be fixing subgroups compares the indices of
`G_K^u ⊔ G_L` in a tower of fields.

## Main results

* `Subgroup.finiteIndex_sup_left`, `Subgroup.finiteIndex_sup_right`: `H ⊔ K` has finite index
  when `H` or `K` does, with additive forms `AddSubgroup.finiteIndex_sup_left` and
  `AddSubgroup.finiteIndex_sup_right`.
* `Subgroup.relIndex_mul_index_sup` and `AddSubgroup.relIndex_mul_index_sup` give the tower
  formula after adjoining a normal subgroup.
* `Subgroup.relIndex_dvd_of_le_sup_zpowers`: adjoining to a normal subgroup `T` an element whose
  `n`-th power lies in `T` multiplies its index by a divisor of `n`.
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
@[to_additive relIndex_mul_index_sup
  /-- Index formula for a tower after adjoining a normal additive subgroup. -/]
theorem relIndex_mul_index_sup (N : Subgroup G) [N.Normal] {A B : Subgroup G} (h : A ≤ B) :
    (N ⊔ A).relIndex B * (N ⊔ B).index = (N ⊔ A).index := by
  have heq : (N ⊔ A).relIndex B = (N ⊔ A).relIndex (N ⊔ B) := by
    calc
      _ = (A.map (QuotientGroup.mk' N)).relIndex (B.map (QuotientGroup.mk' N)) := by
        rw [← relIndex_comap, QuotientGroup.comap_map_mk']
      _ = _ := by rw [relIndex_map_map, QuotientGroup.ker_mk', sup_comm A, sup_comm B]
  rw [heq, relIndex_mul_index (sup_le_sup_left h N)]

/-- Adjoining to a normal subgroup `T` an element `g` with `g ^ n ∈ T` raises the index by a divisor
of `n`: every `L` with `T ≤ L ≤ T ⊔ ⟨g⟩` has `(L : T) ∣ n`. -/
theorem relIndex_dvd_of_le_sup_zpowers {T L : Subgroup G} [T.Normal] {g : G} {n : ℕ}
    (hTL : T ≤ L) (hL : L ≤ T ⊔ zpowers g) (hg : g ^ n ∈ T) : T.relIndex L ∣ n := by
  have h1 : T.relIndex L ∣ T.relIndex (zpowers g) := by
    rw [← relIndex_sup_left (zpowers g) T]
    exact Dvd.intro _ (relIndex_mul_relIndex T L _ hTL hL)
  have h2 := relIndex_dvd_of_le_left (zpowers g)
    (zpowers_le.2 (by simpa using hg) : zpowers (g ^ (n : ℤ)) ≤ T)
  rw [relIndex_zpowers_zpow] at h2
  exact h1.trans (h2.trans (Nat.gcd_dvd_left _ _))

end Subgroup
