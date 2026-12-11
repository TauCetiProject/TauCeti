/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Set.Pairwise.Lattice
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Preorder.Finite

/-!
# Pairwise disjoint families of finite sets

Filtering one member of a pairwise disjoint family by membership in the union of chosen subsets
recovers its own chosen subset (`Finset.filter_exists_mem_eq_of_pairwise_disjoint`).

A finite family of finite sets has a subfamily of pairwise disjoint members that is maximal:
every member of the family that is disjoint from all members of the subfamily belongs to it
(`Finset.exists_subset_pairwiseDisjoint_forall_disjoint_biUnion_mem`). The union of such a
subfamily meets every nonempty member of the family
(`Finset.not_disjoint_biUnion_of_forall_disjoint_biUnion_mem`), which is how it is used in
covering and pigeonhole arguments.
-/

public section

namespace Finset

/-- Filtering a member of a pairwise disjoint family by membership in the union of chosen
subsets recovers its own chosen subset. -/
theorem filter_exists_mem_eq_of_pairwise_disjoint {ι α : Type*} {s t : ι → Finset α}
    (hs : Pairwise (Function.onFun Disjoint s)) (ht : ∀ j, t j ⊆ s j) (k : ι)
    [DecidablePred fun i ↦ ∃ j, i ∈ t j] :
    (s k).filter (fun i ↦ ∃ j, i ∈ t j) = t k := by
  ext i
  simp only [mem_filter]
  constructor
  · rintro ⟨hi, j, hij⟩
    have hjk : j = k := by
      by_contra hne
      exact disjoint_left.1 (hs hne) (ht j hij) hi
    simpa only [hjk] using hij
  · intro hi
    exact ⟨ht k hi, k, hi⟩

variable {β : Type*} [DecidableEq β]

/-- Every finite family of finite sets has a maximal subfamily of pairwise disjoint members:
a pairwise disjoint subfamily `D` such that every member of the family that is disjoint from the
union of `D` already belongs to `D`. -/
theorem exists_subset_pairwiseDisjoint_forall_disjoint_biUnion_mem (F : Finset (Finset β)) :
    ∃ D ⊆ F, (D : Set (Finset β)).PairwiseDisjoint id ∧
      ∀ A ∈ F, Disjoint A (D.biUnion id) → A ∈ D := by
  classical
  obtain ⟨D, -, hD⟩ := (F.powerset.filter fun D : Finset (Finset β) ↦
    (D : Set (Finset β)).PairwiseDisjoint id).exists_le_maximal (a := ∅) (by simp)
  have hD' := hD.prop
  simp only [mem_filter, mem_powerset] at hD'
  refine ⟨D, hD'.1, hD'.2, fun A hA hAD ↦ ?_⟩
  refine hD.le_of_ge (y := insert A D) ?_ (subset_insert A D) (mem_insert_self A D)
  simp only [mem_filter, mem_powerset, coe_insert]
  refine ⟨insert_subset hA hD'.1, hD'.2.insert fun B hB _ ↦ ?_⟩
  exact hAD.mono_right (subset_biUnion_of_mem id hB)

/-- The union of a maximal subfamily of pairwise disjoint members meets every nonempty member of
the family: if every member of `F` that is disjoint from the union of `D` belongs to `D`, then no
nonempty member of `F` is disjoint from the union of `D`. -/
theorem not_disjoint_biUnion_of_forall_disjoint_biUnion_mem {F D : Finset (Finset β)}
    (hD : ∀ A ∈ F, Disjoint A (D.biUnion id) → A ∈ D) {A : Finset β} (hA : A ∈ F)
    (hA0 : A.Nonempty) : ¬Disjoint A (D.biUnion id) := fun hAD ↦
  hA0.ne_empty <| (disjoint_self_iff_empty A).mp <|
    hAD.mono_right (subset_biUnion_of_mem id (hD A hA hAD))

end Finset
