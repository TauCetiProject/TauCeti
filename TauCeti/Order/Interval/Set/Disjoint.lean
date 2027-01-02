/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Interval.Set.Disjoint

/-!
# Disjoint intervals

In a densely ordered linear order, a finite family of disjoint open intervals can be extended
to the right up to prescribed bounds or left endpoints while preserving disjointness.

Two half-open intervals are disjoint if their centers are separated by at least the sum of
their half-widths. In a densely ordered linear order, a family of pairwise disjoint open intervals
covers a nonempty open interval whose ends it misses only if that interval is a member of the
family.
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

/-- Let `S` be a family of pairwise disjoint open intervals, and let `s < t` lie in none of them.
The family covers the open interval from `s` to `t` exactly when that interval is a member. -/
theorem PairwiseDisjoint.Ioo_subset_biUnion_Ioo_iff {α : Type*} [LinearOrder α] [DenselyOrdered α]
    {S : Set (α × α)} {s t : α} (hd : S.PairwiseDisjoint fun q ↦ Ioo q.1 q.2)
    (hst : s < t) (hs : s ∉ ⋃ q ∈ S, Ioo q.1 q.2) (ht : t ∉ ⋃ q ∈ S, Ioo q.1 q.2) :
    Ioo s t ⊆ ⋃ q ∈ S, Ioo q.1 q.2 ↔ (s, t) ∈ S := by
  refine ⟨fun h ↦ ?_, fun h ↦ subset_biUnion_of_mem (u := fun q ↦ Ioo q.1 q.2) h⟩
  obtain ⟨z, hz⟩ := exists_between hst
  obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 (h hz)
  have hq12 : q.1 < q.2 := hzq.1.trans hzq.2
  simp only [mem_iUnion₂, not_exists] at hs ht
  -- An end of `q` lies in no open interval of the family, hence not in `Ioo s t`.
  have key {x : α} (hx : x ∈ Icc q.1 q.2) (hx' : x ∉ Ioo q.1 q.2) : x ∉ Ioo s t := by
    intro hxst
    obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 (h hxst)
    obtain rfl : q = r := by_contra fun hqr ↦ (Ioo_disjoint_Ioo.1 (hd hq hr hqr)).not_gt
      (max_lt (lt_min hq12 (hx.1.trans_lt hxr.2))
        (lt_min (hxr.1.trans_le hx.2) (hxr.1.trans hxr.2)))
    exact hx' hxr
  have h1 : q.1 = s := le_antisymm
    (le_of_not_gt fun h ↦ key (left_mem_Icc.2 hq12.le) left_notMem_Ioo
      ⟨h, hzq.1.trans hz.2⟩)
    (le_of_not_gt fun h ↦ hs q hq ⟨h, hz.1.trans hzq.2⟩)
  have h2 : q.2 = t := le_antisymm
    (le_of_not_gt fun h ↦ ht q hq ⟨hzq.1.trans hz.2, h⟩)
    (le_of_not_gt fun h ↦ key (right_mem_Icc.2 hq12.le) right_notMem_Ioo
      ⟨hz.1.trans hzq.2, h⟩)
  rwa [← h1, ← h2]

/-- Let `(xᵢ, yᵢ)` be finitely many disjoint open intervals and `yᵢ ≤ qᵢ`. They can be extended to
disjoint intervals `(xᵢ, zᵢ)` with `yᵢ ≤ zᵢ ≤ qᵢ` such that each `zᵢ` is `qᵢ` or one of the left
endpoints `xⱼ`. -/
theorem exists_pairwiseDisjoint_Ioo_extension {ι α : Type*} [LinearOrder α] [DenselyOrdered α]
    {t : Finset ι} {x y q : ι → α}
    (hyq : ∀ i ∈ t, y i ≤ q i) (hdisj : (t : Set ι).PairwiseDisjoint fun i ↦ Ioo (x i) (y i)) :
    ∃ z : ι → α, (∀ i ∈ t, y i ≤ z i ∧ z i ≤ q i ∧ (z i = q i ∨ ∃ j ∈ t, x j = z i)) ∧
      (t : Set ι).PairwiseDisjoint fun i ↦ Ioo (x i) (z i) := by
  classical
  -- stop at the first left endpoint `x j ≥ y i` or at `q i`, whichever comes first
  let T (i : ι) : Finset α := insert (q i) ((t.image x).filter (y i ≤ ·))
  let z (i : ι) : α := (T i).min' (Finset.insert_nonempty _ _)
  have hzT (i : ι) : z i = q i ∨ (∃ j ∈ t, x j = z i) ∧ y i ≤ z i := by
    simpa only [T, Finset.mem_insert, Finset.mem_filter, Finset.mem_image] using
      (T i).min'_mem (Finset.insert_nonempty _ _)
  have hz (i j : ι) (hj : j ∈ t) (hij : y i ≤ x j) : z i ≤ x j :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem x hj, hij⟩))
  refine ⟨z, fun i hi ↦ ⟨(hzT i).elim (fun h ↦ (hyq i hi).trans_eq h.symm) And.right,
    Finset.min'_le _ _ (Finset.mem_insert_self _ _), (hzT i).imp_right And.left⟩,
    fun i hi j hj hij ↦ ?_⟩
  have hd := hdisj hi hj hij
  simp only [Function.onFun, Ioo_disjoint_Ioo, min_le_iff, le_max_iff] at hd ⊢
  rcases hd with (h | h) | h | h
  exacts [.inl (.inl (hz i i hi h)), .inl (.inr (hz j i hi h)), .inr (.inl (hz i j hj h)),
    .inr (.inr (hz j j hj h))]

end Set
