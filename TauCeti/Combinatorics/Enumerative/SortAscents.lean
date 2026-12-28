/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.Sort
public import TauCeti.Combinatorics.Enumerative.Descent
import TauCeti.Data.Multiset.Sort

/-!
# The ascents of the increasing list of a multiset

For a multiset `M` in a linear order, `Multiset.sortAscents M` is the set of positions at which the
list of the elements of `M` in increasing order goes up. It records where the blocks of equal
elements end: every position is an ascent exactly when the elements of `M` are distinct
(`Multiset.sortAscents_eq_range_iff`). It is a descent set (`TauCeti.descentSet`) for the reversed
order of the elements.

## Main definitions

* `Multiset.sortAscents M`: the positions `j`, counted from `0`, at which the increasing list of
  the elements of `M` has a greater entry at `j + 1` than at `j`.

## Main results

* `Multiset.mem_sortAscents_map_univ_iff`: for a weakly increasing word `g`, the ascents of the
  multiset of its letters are the positions where `g` goes up.
* `StrictMonoOn.sortAscents_map`: the ascents do not change under a relabelling that is strictly
  monotone on the elements of `M`.
* `Multiset.sortAscents_eq_range_iff`: every position is an ascent exactly when the elements of `M`
  are distinct.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.7, pp. 62–64.
-/

public section

open Finset TauCeti

namespace Multiset

variable {α : Type*} [LinearOrder α]

/-- The positions `j`, counted from `0`, at which the list of the elements of `M` in increasing
order goes up: its entry at `j + 1` exists and is greater than its entry at `j`. They are the
descents of this list for the reversed order of the elements. -/
def sortAscents (M : Multiset α) : Finset ℕ :=
  descentSet (OrderDual.toDual ∘ M.sort.get)

/-- `j` is an ascent of the increasing list of `M` exactly when its entry at `j + 1` exists and is
greater than its entry at `j`. -/
@[simp]
theorem mem_sortAscents {M : Multiset α} {j : ℕ} :
    j ∈ M.sortAscents ↔ ∃ h : j + 1 < M.sort.length, M.sort[j] < M.sort[j + 1] := by
  simp only [sortAscents, mem_descentSet, Function.comp_apply, OrderDual.toDual_lt_toDual,
    List.get_eq_getElem]

/-- The ascents of the increasing list of `M` are among `0, …, card M - 2`. -/
theorem sortAscents_subset_range (M : Multiset α) :
    M.sortAscents ⊆ Finset.range (M.card - 1) := by
  rw [← M.length_sort (· ≤ ·)]
  exact descentSet_subset_range _

/-- Relabelling the elements of `M` along a map `f` that is strictly monotone on them does not
change the ascents of the increasing list. -/
theorem _root_.StrictMonoOn.sortAscents_map {β : Type*} [LinearOrder β] {f : α → β}
    {M : Multiset α} (hf : StrictMonoOn f {a | a ∈ M}) :
    (M.map f).sortAscents = M.sortAscents := by
  have hsort : (M.map f).sort = M.sort.map f :=
    (map_sort f M (· ≤ ·) (· ≤ ·) fun _ ha _ hb ↦ (hf.le_iff_le ha hb).symm).symm
  have hmem (i : ℕ) (hi : i < (M.sort (· ≤ ·)).length) : (M.sort (· ≤ ·))[i] ∈ {a | a ∈ M} :=
    (mem_sort (· ≤ ·)).1 (List.getElem_mem hi)
  ext j
  simp only [mem_sortAscents, hsort, List.length_map, List.getElem_map,
    hf.lt_iff_lt (hmem _ _) (hmem _ _)]

/-- For a weakly increasing word `g` with content `M`, the ascents of the increasing list of `M` are
the positions where `g` goes up. -/
theorem mem_sortAscents_map_univ_iff {n : ℕ} {g : Fin n → α} (hg : Monotone g) {i j : Fin n}
    (hij : (j : ℕ) = i + 1) : (i : ℕ) ∈ (univ.val.map g).sortAscents ↔ g i < g j := by
  have hsort : (univ.val.map g).sort = List.ofFn g :=
    ((eq_sort_iff _).2 ⟨hg.sortedLE_ofFn.pairwise, (Fin.univ_val_map g).symm⟩).symm
  simp only [mem_sortAscents, hsort, List.getElem_ofFn, List.length_ofFn, Fin.eta, ← hij,
    j.isLt, exists_true_left]

/-- Every position `0, …, card M - 2` is an ascent of the increasing list of `M` exactly when the
elements of `M` are distinct. -/
theorem sortAscents_eq_range_iff {M : Multiset α} :
    M.sortAscents = Finset.range (M.card - 1) ↔ M.Nodup := by
  have hnodup : M.Nodup ↔ M.sort.IsChain (· < ·) := by
    rw [← List.sortedLT_iff_isChain, List.sortedLT_iff_nodup_and_sortedLE,
      and_iff_left (M.pairwise_sort (· ≤ ·)).sortedLE, ← coe_nodup, M.sort_eq]
  rw [hnodup, List.isChain_iff_getElem]
  refine ⟨fun h j hj ↦ ?_, fun h ↦ M.sortAscents_subset_range.antisymm fun j hj ↦ ?_⟩
  · have hmem : j ∈ M.sortAscents := by
      rw [h, Finset.mem_range]
      exact Nat.lt_sub_of_add_lt (by rwa [length_sort] at hj)
    exact (mem_sortAscents.1 hmem).2
  · have hlt : j + 1 < M.sort.length := by
      rw [length_sort]
      exact Nat.add_lt_of_lt_sub (Finset.mem_range.1 hj)
    exact mem_sortAscents.2 ⟨hlt, h j hlt⟩

end Multiset
