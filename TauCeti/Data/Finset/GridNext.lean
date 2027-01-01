/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Set.Disjoint
public import Mathlib.Order.WithBot
import Mathlib.Tactic.Abel

/-!
# The successor of a point in a finite grid

For a finite set `G` of points of a linear order, `G.gridNext s` is the least element of `G`
strictly larger than `s`, or `s` itself if there is none. The point `s` need not belong to `G`. The
intervals `(s, G.gridNext s]`, for `s ∈ G`, partition the interval between the least and the
greatest elements of `G`, and sums over `G` of the increments `f (G.gridNext s) - f s` telescope.
This describes a finite subdivision of a time interval without enumerating its points.

## Main definitions

* `Finset.gridNext`: the successor of a point in a finite set.

## Main statements

* `Finset.pairwiseDisjoint_Ioc_gridNext`: the intervals `(s, G.gridNext s]`, `s ∈ G`, are pairwise
  disjoint.
* `Finset.exists_mem_Ico_gridNext`, `Finset.biUnion_Ioc_gridNext`: the intervals between
  consecutive points of the grid cover the interval between two of its points.
* `Finset.sum_gridNext_sub`: telescoping along a finite grid.
* `Finset.exists_sum_filter_gridNext_sub_eq`: telescoping along a finite grid before a time `r`.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/BichtelerDellacherie/Grid.lean` by Rémy Degenne, declarations `gridNext`,
`pairwiseDisjoint_Ioc_gridNext`, `sum_gridNext_sub` and the order lemmas about `gridNext`.
-/

public section

namespace Finset

variable {ι : Type*} [LinearOrder ι] {G : Finset ι} {s u : ι}

/-- The successor of `s` in the finite set `G`: the least element of `G` strictly larger than `s`,
or `s` itself if there is none. -/
def gridNext (G : Finset ι) (s : ι) : ι :=
  {u ∈ G | s < u}.min.untopD s

/-- Either no point of `G` is larger than `s` and `G.gridNext s = s`, or `G.gridNext s` is the least
point of `G` larger than `s`. -/
private theorem gridNext_cases (G : Finset ι) (s : ι) :
    ((∀ u ∈ G, u ≤ s) ∧ G.gridNext s = s) ∨
      (G.gridNext s ∈ G ∧ s < G.gridNext s ∧ ∀ u ∈ G, s < u → G.gridNext s ≤ u) := by
  rcases {u ∈ G | s < u}.eq_empty_or_nonempty with h | h
  · refine .inl ⟨fun u hu ↦ not_lt.1 (filter_eq_empty_iff.1 h hu), ?_⟩
    rw [gridNext, h, min_empty, WithTop.untopD_top]
  · have heq : G.gridNext s = {u ∈ G | s < u}.min' h := by
      rw [gridNext, ← coe_min' h, WithTop.untopD_coe]
    have hmem := mem_filter.1 (min'_mem _ h)
    rw [heq]
    exact .inr ⟨hmem.1, hmem.2, fun u hu hsu ↦ min'_le _ _ (mem_filter.2 ⟨hu, hsu⟩)⟩

@[simp, grind .]
theorem le_gridNext (G : Finset ι) (s : ι) : s ≤ G.gridNext s := by
  grind [gridNext_cases G s]

/-- The successor of `s` in `G` is at most every point of `G` larger than `s`. -/
theorem gridNext_le (hu : u ∈ G) (hsu : s < u) : G.gridNext s ≤ u := by
  grind [gridNext_cases G s]

grind_pattern gridNext_le => G.gridNext s, u ∈ G

/-- The successor of a point of `G` is a point of `G`. -/
theorem gridNext_mem (hs : s ∈ G) : G.gridNext s ∈ G := by
  grind [gridNext_cases G s]

grind_pattern gridNext_mem => G.gridNext s, s ∈ G

/-- If `s` has a point of `G` strictly after it, its successor is a point of `G`. -/
@[grind →]
theorem gridNext_mem_of_lt (h : s < G.gridNext s) : G.gridNext s ∈ G := by
  grind [gridNext_cases G s]

@[simp]
theorem lt_gridNext_iff : s < G.gridNext s ↔ ∃ u ∈ G, s < u := by
  grind [gridNext_cases G s]

@[simp]
theorem gridNext_eq_self_iff : G.gridNext s = s ↔ ∀ u ∈ G, u ≤ s := by
  grind [gridNext_cases G s]

/-- No point of `G` lies strictly between `s` and its successor. -/
theorem lt_gridNext_iff_le (hu : u ∈ G) (hs : s < G.gridNext s) : u < G.gridNext s ↔ u ≤ s := by
  grind [gridNext_cases G s]

/-- The intervals `(s, G.gridNext s]`, for `s ∈ G`, are pairwise disjoint. -/
theorem pairwiseDisjoint_Ioc_gridNext (G : Finset ι) :
    (G : Set ι).PairwiseDisjoint fun s ↦ Set.Ioc s (G.gridNext s) := by
  intro s hs s' hs' hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact Set.Ioc_disjoint_Ioc_of_le (gridNext_le hs' h)
  · exact (Set.Ioc_disjoint_Ioc_of_le (gridNext_le hs h)).symm

/-- If a downward closed property holds at `a` and fails at `b`, for points `a` and `b` of `G`, then
it holds at some point of `G` in `[a, b)` and fails at its successor. -/
private theorem exists_and_not_gridNext {a b : ι} (ha : a ∈ G) (hb : b ∈ G) {p : ι → Prop}
    (hp : ∀ ⦃u v⦄, u ≤ v → p v → p u) (hpa : p a) (hpb : ¬p b) :
    ∃ s ∈ G, s ∈ Set.Ico a b ∧ p s ∧ ¬p (G.gridNext s) := by
  classical
  have hne : {s ∈ G | p s}.Nonempty := ⟨a, mem_filter.2 ⟨ha, hpa⟩⟩
  obtain ⟨hsG, hs⟩ := mem_filter.1 (max'_mem _ hne)
  have hmax (u : ι) (hu : u ∈ G) (hpu : p u) : u ≤ max' _ hne :=
    le_max' _ u (mem_filter.2 ⟨hu, hpu⟩)
  have hsb : max' _ hne < b := lt_of_not_ge fun h ↦ hpb (hp h hs)
  exact ⟨_, hsG, ⟨hmax a ha hpa, hsb⟩, hs, fun h ↦
    (lt_gridNext_iff.2 ⟨b, hb, hsb⟩).not_ge (hmax _ (gridNext_mem hsG) h)⟩

/-- A point `x ∈ [a, b)`, with `a` and `b` in `G`, lies in one of the intervals `[s, G.gridNext s)`
for a point `s ∈ [a, b)` of `G`. -/
theorem exists_mem_Ico_gridNext {a b x : ι} (ha : a ∈ G) (hb : b ∈ G) (hx : x ∈ Set.Ico a b) :
    ∃ s ∈ G, s ∈ Set.Ico a b ∧ x ∈ Set.Ico s (G.gridNext s) := by
  simpa using exists_and_not_gridNext ha hb (p := (· ≤ x)) (fun _ _ ↦ le_trans) hx.1 hx.2.not_ge

/-- The intervals `(s, G.gridNext s]`, for the points `s ∈ [a, b)` of `G`, cover `(a, b]` if `a` and
`b` are points of `G`. -/
theorem biUnion_Ioc_gridNext {a b : ι} (ha : a ∈ G) (hb : b ∈ G) :
    ⋃ s ∈ {s ∈ G | s ∈ Set.Ico a b}, Set.Ioc s (G.gridNext s) = Set.Ioc a b := by
  ext x
  simp only [Set.mem_iUnion₂, mem_filter, exists_prop, and_assoc]
  refine ⟨fun ⟨s, _, hs, hx⟩ ↦ ⟨hs.1.trans_lt hx.1, hx.2.trans (gridNext_le hb hs.2)⟩, fun hx ↦ ?_⟩
  simpa using exists_and_not_gridNext ha hb (p := (· < x)) (fun _ _ ↦ lt_of_le_of_lt) hx.1
    hx.2.not_gt

/-- **Telescoping along a finite grid.** -/
theorem sum_gridNext_sub {M : Type*} [AddCommGroup M] (f : ι → M) {a b : ι} (ha : a ∈ G)
    (hb : b ∈ G) (hab : a ≤ b) :
    ∑ s ∈ G with a ≤ s ∧ s < b, (f (G.gridNext s) - f s) = f b - f a := by
  induction h : #{s ∈ G | a ≤ s ∧ s < b} using Nat.strong_induction_on generalizing a with
  | _ n ih =>
  rcases hab.eq_or_lt with rfl | hab
  · rw [filter_false_of_mem fun s _ h ↦ (h.1.trans_lt h.2).false, sum_empty, sub_self]
  have hlt : a < G.gridNext a := lt_gridNext_iff.2 ⟨b, hb, hab⟩
  have hsplit : {s ∈ G | a ≤ s ∧ s < b} = insert a {s ∈ G | G.gridNext a ≤ s ∧ s < b} := by
    ext s
    grind
  have hnot : a ∉ {s ∈ G | G.gridNext a ≤ s ∧ s < b} := by grind
  have hcard : #{s ∈ G | G.gridNext a ≤ s ∧ s < b} < n := by
    rw [← h, hsplit, card_insert_of_notMem hnot]
    exact Nat.lt_succ_self _
  rw [hsplit, sum_insert hnot, ih _ hcard (gridNext_mem ha) (gridNext_le hb hab) rfl]
  abel

/-- Let `y` be a path, `a ≤ b` points of `G` and `r` a time. The increments of `y` along `G` between
`a` and `b` and before `r` telescope to `y z - y a` for a point `z ∈ [a, b]` of `G`, which is `a` if
`r ≤ a` and which is not before `r` unless it is `b`. -/
theorem exists_sum_filter_gridNext_sub_eq {M : Type*} [AddCommGroup M] (y : ι → M) {a b : ι}
    (ha : a ∈ G) (hb : b ∈ G) (hab : a ≤ b) (r : WithTop ι) :
    ∃ z ∈ G, z ≤ b ∧ (z = b ∨ r ≤ z) ∧ (r ≤ a → z = a) ∧
      ∑ s ∈ G with a ≤ s ∧ s < b, (if s < r then y (G.gridNext s) - y s else 0) = y z - y a := by
  -- `z` is the first point of `G` after `a` which is `b` or is not before `r`
  have hne : {u ∈ G | a ≤ u ∧ (u = b ∨ r ≤ u)}.Nonempty :=
    filter_nonempty_iff.2 ⟨b, hb, hab, .inl rfl⟩
  obtain ⟨hzG, haz, hz⟩ := mem_filter.1 (min'_mem _ hne)
  have hmin (u : ι) (hu : u ∈ G) (hau : a ≤ u) (h : u = b ∨ r ≤ u) :
      min' _ hne ≤ u := min'_le _ u (mem_filter.2 ⟨hu, hau, h⟩)
  generalize min' _ hne = z at *
  have hzb := hmin b hb hab (.inl rfl)
  refine ⟨z, hzG, hzb, hz, fun h ↦ (hmin a ha le_rfl (.inr h)).antisymm haz, ?_⟩
  rw [← sum_gridNext_sub y ha hzG haz, ← sum_filter, filter_filter]
  refine sum_congr (filter_congr fun s hs ↦ ?_) fun _ _ ↦ rfl
  constructor
  · rintro ⟨⟨has, hsb⟩, hsr⟩
    refine ⟨has, lt_of_not_ge fun hzs ↦ ?_⟩
    rcases hz with rfl | hz
    · exact hzs.not_gt hsb
    · exact (hz.trans (WithTop.coe_le_coe.2 hzs)).not_gt hsr
  · rintro ⟨has, hsz⟩
    exact ⟨⟨has, hsz.trans_le hzb⟩, lt_of_not_ge fun h ↦ (hmin s hs has (.inr h)).not_gt hsz⟩

end Finset
