/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import Mathlib.GroupTheory.Index

/-!
# Recognizing a dihedral group by a cyclic subgroup of index two

In a pair stabilizer the rotations arise as the pointwise stabilizer, with no preferred
generator. The criterion below reduces this description to the two generating involutions
of `TauCeti.nonempty_dihedralGroup_mulEquiv`.
-/

public section

namespace Subgroup

/-- A cyclic subgroup of index two whose complementary coset consists of involutions
exhibits the ambient group as dihedral. This includes the infinite cyclic case, with
`DihedralGroup 0` the infinite dihedral group. -/
theorem nonempty_dihedralGroup_mulEquiv_of_index_eq_two {G : Type*} [Group G]
    (H : Subgroup G) [IsCyclic H] (hi : H.index = 2) (hsq : ∀ g ∉ H, g ^ 2 = 1) :
    Nonempty (DihedralGroup (Nat.card H) ≃* G) := by
  obtain ⟨s, hs, hcoset⟩ := index_eq_two_iff_exists_notMem_and.mp hi
  obtain ⟨r, hr⟩ := H.isCyclic_iff_exists_zpowers_eq.mp inferInstance
  have hrH : r ∈ H := hr ▸ mem_zpowers r
  have ht : s * r ∉ H := by rwa [H.mul_mem_cancel_right hrH]
  have hss := pow_two s ▸ hsq s hs
  have hst : s * (s * r) = r := by rw [← mul_assoc, hss, one_mul]
  refine TauCeti.nonempty_dihedralGroup_mulEquiv (s := s) (t := s * r)
    hss (pow_two (s * r) ▸ hsq _ ht)
    (fun h ↦ hs (by rw [h]; exact H.one_mem)) (fun h ↦ ht (by rw [h]; exact H.one_mem)) ?_ ?_
  · rw [hst, ← hr, Nat.card_zpowers]
  · let L := closure ({s, s * r} : Set G)
    have hsL : s ∈ L := subset_closure (by simp)
    have hrL : r ∈ L := hst ▸ L.mul_mem hsL (subset_closure (by simp))
    have hle : H ≤ L := hr ▸ zpowers_le.mpr hrL
    apply eq_top_iff.mpr
    intro g _
    rcases hcoset g with hg | hg
    · exact (L.mul_mem_cancel_right hsL).mp (hle hg)
    · exact hle hg

end Subgroup
