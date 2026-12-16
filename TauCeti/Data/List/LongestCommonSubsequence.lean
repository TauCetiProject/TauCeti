/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Sublists
import Mathlib.Data.List.MinMax
import Mathlib.Order.Nat

/-!
# Longest common subsequences

The length `TauCeti.lcsLength u v` of a longest common subsequence of two lists `u` and `v`: the
largest length of a list that is a sublist (`List.Sublist`, not necessarily contiguous) of both.
It is computed as the maximum of the lengths of those sublists of `u` that are sublists of `v`.

## Main results

* `TauCeti.lcsLength`: the length of a longest common subsequence.
* `TauCeti.exists_sublist_length_eq_lcsLength`: some common sublist has length `lcsLength u v`.
* `List.Sublist.length_le_lcsLength`: every common sublist has length at most `lcsLength u v`;
  together with the previous result, `lcsLength u v` is the largest length of a common sublist
  (`TauCeti.lcsLength_le_iff`).
* `TauCeti.lcsLength_comm`, `TauCeti.lcsLength_le_length_left`,
  `TauCeti.lcsLength_le_length_right`, `TauCeti.lcsLength_self`: symmetry and the trivial bounds.
* `TauCeti.lcsLength_add_lcsLength_le`: superadditivity under concatenation,
  `lcsLength u v + lcsLength u' v' ≤ lcsLength (u ++ u') (v ++ v')`.
* `TauCeti.min_count_le_lcsLength`: a letter occurring `k` times in `u` and `l` times in `v` gives
  a common subsequence of length `min k l`.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019,
  Example 6.4.4, p. 297.
-/

public section

namespace TauCeti

variable {α : Type*} [DecidableEq α]

/-- The length of a longest common subsequence of the lists `u` and `v`: the largest length of a
list that is a sublist of both. -/
def lcsLength (u v : List α) : ℕ :=
  ((u.sublists.filter fun w ↦ decide (w.Sublist v)).map List.length).foldr max 0

/-- Unfolding lemma for `lcsLength`: the maximum (or `0`) of the lengths of the sublists of `u`
that are sublists of `v`. -/
theorem lcsLength_def (u v : List α) :
    lcsLength u v =
      ((u.sublists.filter fun w ↦ decide (w.Sublist v)).map List.length).foldr max 0 :=
  (rfl)

/-- Some common sublist of `u` and `v` has length `lcsLength u v`. -/
theorem exists_sublist_length_eq_lcsLength (u v : List α) :
    ∃ w : List α, w.Sublist u ∧ w.Sublist v ∧ w.length = lcsLength u v := by
  set l := (u.sublists.filter fun w ↦ decide (w.Sublist v)).map List.length
  have hnil : [].length ∈ l :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_sublists.mpr (List.nil_sublist u),
      decide_eq_true (List.nil_sublist v)⟩)
  have hne : l ≠ [] := List.ne_nil_of_mem hnil
  -- On `ℕ`, the bottom element is `0`, so `lcsLength u v` is the maximum of `l`.
  have hmax : ((lcsLength u v : ℕ) : WithBot ℕ) = l.maximum := by
    rw [lcsLength_def, ← List.foldr_max_of_ne_nil hne, Nat.bot_eq_zero]
  obtain ⟨w, hw, hlen⟩ := List.mem_map.mp (List.maximum_mem hmax.symm)
  obtain ⟨hwu, hwv⟩ := List.mem_filter.mp hw
  exact ⟨w, List.mem_sublists.mp hwu, of_decide_eq_true hwv, hlen⟩

/-- Every common sublist of `u` and `v` has length at most `lcsLength u v`. -/
theorem _root_.List.Sublist.length_le_lcsLength {u v w : List α} (hu : w.Sublist u)
    (hv : w.Sublist v) : w.length ≤ lcsLength u v :=
  List.le_max_of_le' 0 (List.mem_map_of_mem (List.mem_filter.mpr
    ⟨List.mem_sublists.mpr hu, decide_eq_true hv⟩)) le_rfl

/-- `lcsLength u v ≤ k` if and only if every common sublist of `u` and `v` has length at most
`k`. -/
theorem lcsLength_le_iff {u v : List α} {k : ℕ} :
    lcsLength u v ≤ k ↔ ∀ w : List α, w.Sublist u → w.Sublist v → w.length ≤ k := by
  refine ⟨fun h w hu hv ↦ (hu.length_le_lcsLength hv).trans h, fun h ↦ ?_⟩
  obtain ⟨w, hu, hv, hw⟩ := exists_sublist_length_eq_lcsLength u v
  exact hw ▸ h w hu hv

/-- `k ≤ lcsLength u v` if and only if some common sublist of `u` and `v` has length at least
`k`. -/
theorem le_lcsLength_iff {u v : List α} {k : ℕ} :
    k ≤ lcsLength u v ↔ ∃ w : List α, w.Sublist u ∧ w.Sublist v ∧ k ≤ w.length := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hu, hv, hk⟩ ↦ hk.trans (hu.length_le_lcsLength hv)⟩
  obtain ⟨w, hu, hv, hw⟩ := exists_sublist_length_eq_lcsLength u v
  exact ⟨w, hu, hv, hw ▸ h⟩

/-- The longest common subsequence is symmetric in its two arguments. -/
theorem lcsLength_comm (u v : List α) : lcsLength u v = lcsLength v u :=
  le_antisymm (lcsLength_le_iff.mpr fun _ hu hv ↦ hv.length_le_lcsLength hu)
    (lcsLength_le_iff.mpr fun _ hv hu ↦ hu.length_le_lcsLength hv)

/-- A longest common subsequence of `u` and `v` is no longer than `u`. -/
theorem lcsLength_le_length_left (u v : List α) : lcsLength u v ≤ u.length :=
  lcsLength_le_iff.mpr fun _ hu _ ↦ hu.length_le

/-- A longest common subsequence of `u` and `v` is no longer than `v`. -/
theorem lcsLength_le_length_right (u v : List α) : lcsLength u v ≤ v.length :=
  lcsLength_le_iff.mpr fun _ _ hv ↦ hv.length_le

/-- The longest common subsequence of a list with itself is the whole list. -/
@[simp]
theorem lcsLength_self (u : List α) : lcsLength u u = u.length :=
  le_antisymm (lcsLength_le_length_left u u)
    ((List.Sublist.refl u).length_le_lcsLength (List.Sublist.refl u))

/-- The empty list has no nonempty common subsequence with any list. -/
@[simp]
theorem lcsLength_nil_left (v : List α) : lcsLength [] v = 0 :=
  Nat.le_zero.mp (lcsLength_le_length_left [] v)

/-- No list has a nonempty common subsequence with the empty list. -/
@[simp]
theorem lcsLength_nil_right (u : List α) : lcsLength u [] = 0 :=
  Nat.le_zero.mp (lcsLength_le_length_right u [])

/-- **Superadditivity of the longest common subsequence.** Concatenating a common subsequence of
`u, v` with one of `u', v'` gives a common subsequence of `u ++ u'` and `v ++ v'`. -/
theorem lcsLength_add_lcsLength_le (u v u' v' : List α) :
    lcsLength u v + lcsLength u' v' ≤ lcsLength (u ++ u') (v ++ v') := by
  obtain ⟨w, hu, hv, hw⟩ := exists_sublist_length_eq_lcsLength u v
  obtain ⟨w', hu', hv', hw'⟩ := exists_sublist_length_eq_lcsLength u' v'
  rw [← hw, ← hw', ← List.length_append]
  exact (hu.append hu').length_le_lcsLength (hv.append hv')

/-- If the letter `a` occurs `k` times in `u` and `l` times in `v`, the word `a^{min k l}` is a
common subsequence, so `min k l ≤ lcsLength u v`. -/
theorem min_count_le_lcsLength (a : α) (u v : List α) :
    min (u.count a) (v.count a) ≤ lcsLength u v := by
  simpa only [List.length_replicate] using
    (List.replicate_sublist_iff.mpr (min_le_left _ _)).length_le_lcsLength
      (List.replicate_sublist_iff.mpr (min_le_right _ _))

end TauCeti
