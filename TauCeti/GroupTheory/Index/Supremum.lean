/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Index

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
* `Subgroup.relIndex_dvd_of_le_sup_zpowers`: if `T` is normal and `g ^ n ∈ T`, the relative index
  of `T` in any subgroup of `T ⊔ ⟨g⟩` divides `n`, with additive form
  `AddSubgroup.relIndex_dvd_of_le_sup_zmultiples`. In particular, adjoining `g` to `T` divides the
  index of `T`, when finite, by a divisor of `n`.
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

/-- If `T` is normal and `g ^ n ∈ T`, then the relative index of `T` in any subgroup `L` of
`T ⊔ ⟨g⟩` divides `n`. For `L = T ⊔ ⟨g⟩` this says that adjoining `g` to `T` divides the index of
`T`, when finite, by a divisor of `n`. -/
@[to_additive
/-- If `T` is normal and `n • g ∈ T`, then the relative index of `T` in any additive subgroup `L` of
`T ⊔ ⟨g⟩` divides `n`. For `L = T ⊔ ⟨g⟩` this says that adjoining `g` to `T` divides the index of
`T`, when finite, by a divisor of `n`. -/]
theorem relIndex_dvd_of_le_sup_zpowers {T L : Subgroup G} [T.Normal] {g : G} {n : ℕ}
    (hL : L ≤ T ⊔ zpowers g) (hg : g ^ n ∈ T) : T.relIndex L ∣ n := by
  refine (relIndex_dvd_of_le_right hL).trans ?_
  rw [relIndex_sup_left, relIndex, ← pow_mem_iff_index_dvd _ (zpowers_mk_self_eq_top g),
    mem_subgroupOf, coe_pow]
  exact hg

end Subgroup
