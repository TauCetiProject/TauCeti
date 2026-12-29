/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.SortAscents
public import TauCeti.Combinatorics.Enumerative.WordsOfContent.Basic
import TauCeti.Combinatorics.Enumerative.PPartition.Chain
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.Data.Sym.Basic

/-!
# Standardization of the words with given letters

Standardization replaces the letters of a word by their ranks, equal letters being ranked from left
to right, and preserves the descents of the word (`TauCeti.descentSet_standardize`). On the words
with a given multiset `M` of letters it is injective, and this file finds its image: it consists of
the permutations `σ` such that every descent `j` of `σ⁻¹` is a position where the letters of `M`, in
increasing order, change (`Multiset.sortAscents M`). This turns statements about descents of words
with repeated letters into statements about permutations.

## Main results

* `TauCeti.bijOn_standardize_wordsOfContent`: standardization is a bijection from the words with
  content `M` onto the permutations `σ` with `descentSet σ⁻¹ ⊆ M.sortAscents`.
* `TauCeti.sum_wordsOfContent_standardize`: a sum over the words with content `M` whose terms depend
  only on the standardization is a sum over these permutations.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.7, pp. 62–64.
-/

public section

open Finset

namespace TauCeti

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- For a weakly increasing word `g`, a permutation `σ` is the standardization of `g ∘ σ` exactly
when every descent of `σ⁻¹` is a position where `g` goes up. -/
theorem standardize_comp_eq_self_iff_descentSet_subset {g : Fin n → α} (hg : Monotone g)
    {σ : Equiv.Perm (Fin n)} :
    Tuple.standardize (g ∘ σ) = σ ↔ descentSet ⇑σ⁻¹ ⊆ (univ.val.map g).sortAscents := by
  -- Both sides say that `g` is a P-partition of the chain `Fin n` labelled by `σ⁻¹`.
  have hcomp : (g ∘ σ) ∘ ⇑σ⁻¹ = g := by rw [Equiv.Perm.inv_def, Equiv.comp_symm_eq]
  rw [Tuple.standardize_eq_iff_isPPartition, hcomp, isPPartition_fin_iff_monotone_descentSet,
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
  obtain ⟨g, hg, hgM⟩ := Sym.exists_monotone_ofFn_eq (⟨M, hM⟩ : Sym α n)
  obtain rfl : univ.val.map g = M := by rw [Fin.univ_val_map, ← Sym.coe_ofFn, hgM, Sym.coe_mk]
  have hw {w : Fin n → α} (h : w ∈ wordsOfContent n (univ.val.map g)) :
      g ∘ Tuple.standardize w = w := by
    obtain ⟨τ, rfl⟩ := Function.exists_perm_of_map_univ_eq (mem_wordsOfContent.1 h)
    -- Sorting `g ∘ τ` gives back the weakly increasing word `g`.
    have hsort : (g ∘ τ) ∘ ⇑(Tuple.standardize (g ∘ τ))⁻¹ = g := by
      rw [Tuple.standardize_def, inv_inv, Tuple.comp_perm_comp_sort_eq_comp_sort,
        Tuple.sort_eq_refl_iff_monotone.2 hg, Equiv.coe_refl, Function.comp_id]
    rwa [Equiv.Perm.inv_def, Equiv.comp_symm_eq, eq_comm] at hsort
  refine ⟨fun w h ↦ ?_, fun w h w' h' heq ↦ ?_, fun σ hσ ↦ ⟨g ∘ σ, ?_, ?_⟩⟩
  · exact (standardize_comp_eq_self_iff_descentSet_subset hg).1 (by rw [hw h])
  · rw [← hw h, heq, hw h']
  · exact mem_coe.2 ((comp_perm_mem_wordsOfContent σ).2 (mem_wordsOfContent.2 rfl))
  · exact (standardize_comp_eq_self_iff_descentSet_subset hg).2 hσ

/-- **Sums over the words with given letters through standardization**: for a multiset `M` with `n`
elements, summing a function of the standardization over the words with content `M` is summing this
function over the permutations `σ` of `Fin n` such that every descent of `σ⁻¹` is a position where
the increasing list of `M` goes up. -/
theorem sum_wordsOfContent_standardize {A : Type*} [AddCommMonoid A] {M : Multiset α}
    (hM : M.card = n) (f : Equiv.Perm (Fin n) → A) :
    ∑ w ∈ wordsOfContent n M, f (Tuple.standardize w) =
      ∑ σ : Equiv.Perm (Fin n) with descentSet (σ⁻¹ : Equiv.Perm (Fin n)) ⊆ M.sortAscents, f σ := by
  have h := bijOn_standardize_wordsOfContent hM
  exact sum_nbij Tuple.standardize (fun w hw ↦ (mem_filter_univ _).2 (h.mapsTo hw)) h.injOn
    (by simpa using h.surjOn) fun _ _ ↦ rfl

end TauCeti
