/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Data.Set.Pairwise.Lattice
public import Mathlib.Order.Interval.Set.Disjoint

/-!
# Disjoint intervals

Two half-open intervals are disjoint if their centers are separated by at least the sum of
their half-widths. A family of open intervals with pairwise disjoint closures covers an open
interval whose ends it misses only if that interval is a member of the family.
-/

public section

namespace Set

/-- Half-open intervals centered at `x` and `y` are disjoint if the sum of their half-widths
is at most `|x - y|`. -/
theorem Ioc_disjoint_Ioc_of_add_le_abs_sub {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {x y r s : G} (h : r + s ≤ |x - y|) :
    Disjoint (Ioc (x - r) (x + r)) (Ioc (y - s) (y + s)) := by
  rcases le_abs.mp h with hxy | hyx
  · refine (Ioc_disjoint_Ioc_of_le (le_sub_iff_add_le.mpr ?_)).symm
    simpa only [add_assoc, add_comm, add_left_comm] using le_sub_iff_add_le.mp hxy
  · rw [neg_sub] at hyx
    refine Ioc_disjoint_Ioc_of_le (le_sub_iff_add_le.mpr ?_)
    simpa only [add_assoc, add_comm, add_left_comm] using le_sub_iff_add_le.mp hyx

/-- Let `S` be a family of open intervals whose closures are pairwise disjoint, and let `s < t` lie
in none of them. The family covers the open interval from `s` to `t` exactly when that interval is a
member. -/
theorem Ioo_subset_biUnion_Ioo_iff {α : Type*} [LinearOrder α] [DenselyOrdered α]
    {S : Set (α × α)} {s t : α} (hd : S.PairwiseDisjoint fun q ↦ Icc q.1 q.2)
    (hst : s < t) (hs : s ∉ ⋃ q ∈ S, Ioo q.1 q.2) (ht : t ∉ ⋃ q ∈ S, Ioo q.1 q.2) :
    Ioo s t ⊆ ⋃ q ∈ S, Ioo q.1 q.2 ↔ (s, t) ∈ S := by
  refine ⟨fun h ↦ ?_, fun h ↦ subset_biUnion_of_mem (u := fun q ↦ Ioo q.1 q.2) h⟩
  obtain ⟨z, hz⟩ := exists_between hst
  obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 (h hz)
  simp only [mem_iUnion₂, not_exists] at hs ht
  -- An end of `q` lies in no open interval of the family, hence not in `Ioo s t`.
  have key {x : α} (hx : x ∈ Icc q.1 q.2) (hx' : x ∉ Ioo q.1 q.2) : x ∉ Ioo s t := by
    intro hxst
    obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 (h hxst)
    obtain rfl : q = r := hd.elim_set hq hr x hx (Ioo_subset_Icc_self hxr)
    exact hx' hxr
  have h1 : q.1 = s := le_antisymm
    (le_of_not_gt fun h ↦ key (left_mem_Icc.2 (hzq.1.trans hzq.2).le) left_notMem_Ioo
      ⟨h, hzq.1.trans hz.2⟩)
    (le_of_not_gt fun h ↦ hs q hq ⟨h, hz.1.trans hzq.2⟩)
  have h2 : q.2 = t := le_antisymm
    (le_of_not_gt fun h ↦ ht q hq ⟨hzq.1.trans hz.2, h⟩)
    (le_of_not_gt fun h ↦ key (right_mem_Icc.2 (hzq.1.trans hzq.2).le) right_notMem_Ioo
      ⟨hz.1.trans hzq.2, h⟩)
  rwa [← h1, ← h2]

end Set
