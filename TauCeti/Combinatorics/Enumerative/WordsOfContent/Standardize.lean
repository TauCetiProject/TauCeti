/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.Sort
public import TauCeti.Combinatorics.Enumerative.Descent
public import TauCeti.Combinatorics.Enumerative.WordsOfContent.Basic
import TauCeti.Combinatorics.Enumerative.PPartition
import TauCeti.Data.Fintype.Fiber
import TauCeti.Order.Monotone.Basic
import TauCeti.Order.Prod

/-!
# Standardization of the words with given letters

Standardization replaces the letters of a word by their ranks, equal letters being ranked from left
to right, and preserves the descents of the word (`TauCeti.descentSet_standardize`). On the words
with a given multiset `M` of letters it is injective, and this file finds its image: it consists of
the permutations `σ` such that every descent `j` of `σ⁻¹` is a position where the letters of `M`, in
increasing order, change. This turns statements about descents of words with repeated letters into
statements about permutations.

## Main definitions

* `Multiset.sortAscents M`: the positions `j`, counted from `0`, at which the increasing list of
  the elements of `M` has different entries at `j` and `j + 1`.

## Main results

* `TauCeti.bijOn_standardize_wordsOfContent`: standardization is a bijection from the words with
  content `M` onto the permutations `σ` with `descentSet σ⁻¹ ⊆ M.sortAscents`.
* `Multiset.sortAscents_eq_range_iff`: every position is an ascent exactly when the elements of `M`
  are distinct.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.7, pp. 62–64.
-/

public section

open Finset

/-! ### The ascents of the increasing list of a multiset -/

namespace Multiset

variable {α : Type*} [LinearOrder α]

/-- The positions `j`, counted from `0`, at which the list of the elements of `M` in increasing
order goes up: its entries at `j` and `j + 1` both exist and differ. -/
def sortAscents (M : Multiset α) : Finset ℕ :=
  {j ∈ Finset.range (M.card - 1) | M.sort[j]? ≠ M.sort[j + 1]?}

/-- `j` is an ascent of the increasing list of `M` exactly when its entry at `j + 1` exists and is
greater than its entry at `j`. -/
theorem mem_sortAscents {M : Multiset α} {j : ℕ} :
    j ∈ M.sortAscents ↔ ∃ h : j + 1 < M.sort.length, M.sort[j] < M.sort[j + 1] := by
  rw [sortAscents, Finset.mem_filter, Finset.mem_range, ← Nat.add_lt_iff_lt_sub_right,
    ← M.length_sort (· ≤ ·), ← exists_prop]
  refine exists_congr fun h ↦ ?_
  have hle : M.sort[j] ≤ M.sort[j + 1] :=
    List.pairwise_iff_getElem.1 (M.pairwise_sort (· ≤ ·)) j (j + 1) (by omega) h (by omega)
  rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (by omega), ne_eq, Option.some_inj,
    hle.lt_iff_ne]

/-- The ascents of the increasing list of `M` are among `0, …, card M - 2`. -/
theorem sortAscents_subset_range (M : Multiset α) :
    M.sortAscents ⊆ Finset.range (M.card - 1) :=
  Finset.filter_subset _ _

/-- For a weakly increasing word `g` with content `M`, the ascents of the increasing list of `M` are
the positions where `g` goes up. -/
theorem mem_sortAscents_map_univ_iff {n : ℕ} {g : Fin n → α} (hg : Monotone g) {i j : Fin n}
    (hij : (j : ℕ) = i + 1) : (i : ℕ) ∈ (univ.val.map g).sortAscents ↔ g i < g j := by
  have hsort : (univ.val.map g).sort = List.ofFn g := by
    rw [Fin.univ_val_map, coe_sort]
    exact List.mergeSort_eq_self _ hg.sortedLE_ofFn.pairwise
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

/-! ### Standardization -/

namespace TauCeti

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- For a weakly increasing word `g`, a permutation `σ` is the standardization of `g ∘ σ` exactly
when every descent of `σ⁻¹` is a position where `g` goes up. -/
theorem standardize_comp_eq_self_iff_descentSet_subset {g : Fin n → α} (hg : Monotone g)
    {σ : Equiv.Perm (Fin n)} :
    Tuple.standardize (g ∘ σ) = σ ↔ descentSet ⇑σ⁻¹ ⊆ (univ.val.map g).sortAscents := by
  -- Both sides say that `g` is a P-partition of the chain `Fin n` labelled by `σ⁻¹`.
  have hP : IsPPartition ⇑σ⁻¹ g ↔ ∀ ⦃a b⦄, a < b → g a = g b → σ⁻¹ a < σ⁻¹ b := by
    rw [← σ⁻¹.injective.forall_le_imp_le_iff_forall_lt_imp_lt]
    simp only [isPPartition_iff_monotone_toLex, monotone_toLex_mk_iff, hg, true_and]
  rw [Tuple.standardize_comp_eq_self_iff hg, ← hP, isPPartition_fin_iff_monotone_descentSet,
    and_iff_right hg]
  refine ⟨fun h i hi ↦ ?_, fun h i j hi hij ↦ (Multiset.mem_sortAscents_map_univ_iff hg hij).1
    (h hi)⟩
  have hlt := lt_of_mem_descentSet hi
  exact (Multiset.mem_sortAscents_map_univ_iff hg (i := ⟨i, by omega⟩) (j := ⟨i + 1, hlt⟩) rfl).2
    (h _ _ hi rfl)

/-- **Standardization of the words with given letters**: for a multiset `M` with `n` elements,
standardization is a bijection from the words with content `M` onto the permutations `σ` of `Fin n`
such that every descent of `σ⁻¹` is a position where the increasing list of `M` goes up. -/
theorem bijOn_standardize_wordsOfContent {M : Multiset α} (hM : M.card = n) :
    Set.BijOn Tuple.standardize (wordsOfContent n M : Set (Fin n → α))
      {σ | descentSet ⇑σ⁻¹ ⊆ M.sortAscents} := by
  -- The weakly increasing word `g` with content `M`; every word with content `M` is `g ∘ σ` for
  -- its standardization `σ`.
  obtain ⟨u, hu⟩ := Multiset.exists_map_univ_eq (X := Fin n) M (by simpa using hM)
  obtain ⟨g, hg, rfl⟩ : ∃ g : Fin n → α, Monotone g ∧ univ.val.map g = M :=
    ⟨u ∘ Tuple.sort u, Tuple.monotone_sort u,
      by rw [← Multiset.map_map, Multiset.map_univ_val_equiv, hu]⟩
  have hw {w : Fin n → α} (h : w ∈ wordsOfContent n (univ.val.map g)) :
      g ∘ Tuple.standardize w = w := by
    obtain ⟨τ, rfl⟩ := Function.exists_perm_of_map_univ_eq (mem_wordsOfContent.1 h)
    have := Tuple.unique_monotone (f := g) (σ := τ * (Tuple.standardize (g ∘ τ))⁻¹) (τ := 1)
      (Tuple.monotone_comp_standardize_inv (g ∘ τ)) hg
    exact funext fun i ↦ by simpa using (congrFun this (Tuple.standardize (g ∘ τ) i)).symm
  refine ⟨fun w h ↦ ?_, fun w h w' h' heq ↦ ?_, fun σ hσ ↦ ⟨g ∘ σ, ?_, ?_⟩⟩
  · exact (standardize_comp_eq_self_iff_descentSet_subset hg).1 (by rw [hw h])
  · rw [← hw h, heq, hw h']
  · exact mem_coe.2 ((comp_perm_mem_wordsOfContent σ).2 (mem_wordsOfContent.2 rfl))
  · exact (standardize_comp_eq_self_iff_descentSet_subset hg).2 hσ

end TauCeti
