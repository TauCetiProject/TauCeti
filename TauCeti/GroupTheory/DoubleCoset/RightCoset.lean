/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset

/-!
# Decomposing a double coset into right cosets

A double coset `HgK` is a union of right cosets `Hx`. Mathlib's `doubleCoset_union_rightCoset`
writes it as the union of the cosets `H(gk)` over all `k ∈ K`, with repetitions. This file gives
the criterion used to certify an explicit family of representatives `x i` for these cosets:

* the cosets `H (x i)` make up `HgK` when every `x i` lies in `HgK` and every `gk`, `k ∈ K`, lies
  in the coset of some `x i`, that is `g k (x i)⁻¹ ∈ H`
  (`Subgroup.doubleCoset_eq_iUnion_rightCosets`);
* the cosets `H (x i)` are pairwise disjoint when `x i (x j)⁻¹ ∈ H` forces `i = j`
  (`Subgroup.pairwise_disjoint_rightCoset`).

Both conditions are checked on elements, so a concrete family of matrices can be verified entry
by entry. Right cosets are the ones that index Hecke operators acting on the right,
`φ ↦ ∑ᵢ φ ∣ xᵢ` for `HgH = ⊔ᵢ H xᵢ`; the left-coset decomposition is
`DoubleCoset.doubleCoset_eq_iUnion_leftCosets`.
-/

public section

open Function MulOpposite DoubleCoset
open scoped Pointwise

namespace Subgroup

variable {G ι : Type*} [Group G]

/-- **A double coset as a union of given right cosets.** If every `x i` lies in `HgK` and every
`g k`, `k ∈ K`, lies in the right coset `H (x i)` of some `i`, then `HgK` is the union of the
right cosets `H (x i)`. -/
theorem doubleCoset_eq_iUnion_rightCosets (H K : Subgroup G) {g : G} {x : ι → G}
    (hx : ∀ i, x i ∈ doubleCoset g H K) (hcover : ∀ k ∈ K, ∃ i, g * k * (x i)⁻¹ ∈ H) :
    doubleCoset g H K = ⋃ i, op (x i) • (H : Set G) := by
  refine subset_antisymm ?_ (Set.iUnion_subset fun i ↦ ?_)
  · rw [← doubleCoset_union_rightCoset]
    refine Set.iUnion_subset fun k ↦ ?_
    obtain ⟨i, hi⟩ := hcover k k.property
    exact Set.subset_iUnion_of_subset i
      ((rightCoset_eq_iff H).mpr (by simpa using H.inv_mem hi)).subset
  · rintro _ ⟨h, hh, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := mem_doubleCoset.mp (hx i)
    exact mem_doubleCoset.mpr ⟨h * a, H.mul_mem hh ha, b, hb, by simp [hab, mul_assoc]⟩

/-- **Distinct right cosets.** If `x i (x j)⁻¹ ∈ H` only for `i = j`, the right cosets
`H (x i)` are pairwise disjoint. -/
theorem pairwise_disjoint_rightCoset (H : Subgroup G) {x : ι → G}
    (hx : ∀ i j, x i * (x j)⁻¹ ∈ H → i = j) :
    Pairwise (Disjoint on fun i ↦ op (x i) • (H : Set G)) := by
  refine fun i j hij ↦ Set.disjoint_left.mpr fun y hi hj ↦ hij (hx i j ?_)
  rw [mem_rightCoset_iff] at hi hj
  simpa [mul_assoc] using H.mul_mem (H.inv_mem hi) hj

end Subgroup
