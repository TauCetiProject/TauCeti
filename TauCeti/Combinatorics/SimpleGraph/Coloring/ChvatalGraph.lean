/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Extremal

import TauCeti.Combinatorics.SimpleGraph.Coloring.Compl
import TauCeti.Combinatorics.SimpleGraph.Coloring.Degeneracy
import TauCeti.Combinatorics.SimpleGraph.Degree

/-!
# Colouring Chvátal's graphs

For `2 * m < n`, the vertices from `m` onwards form a clique of size `n - m` in
`chvatalGraph m n`. The remaining vertices have degree `m`. The degeneracy is therefore
`n - m - 1` and the Szekeres–Wilf bound gives the exact chromatic number `n - m`.
The first `m + 1` vertices form an independent set, which the Nordhaus–Gaddum sum bound
shows is maximum.

See Bondy–Murty, *Graph Theory with Applications*, Exercises 8.1.4 (b) and 8.1.5,
p. 121, for the sum and degeneracy bounds.
-/

public section

open Finset SimpleGraph

namespace TauCeti

variable {m n : ℕ}

private theorem sub_le_chromaticNumber_chvatalGraph :
    ↑(n - m) ≤ (chvatalGraph m n).chromaticNumber := by
  rw [← Fin.card_filter_le_val]
  apply IsClique.card_le_chromaticNumber
  simp only [isClique_iff, Set.Pairwise, mem_coe, mem_filter, mem_univ, true_and]
  exact fun _ hi _ hj hne ↦ chvatalGraph_adj.mpr ⟨hne, .inr (.inr ⟨hi, hj⟩)⟩

/-- For `2 * m < n`, the least bound on the minimum degree of every nonempty induced subgraph
of Chvátal's graph is `n - m - 1`. -/
theorem isLeast_forall_exists_card_le_chvatalGraph (hmn : 2 * m < n) :
    IsLeast {k : ℕ | ∀ s : Finset (Fin n), s.Nonempty →
      ∃ x ∈ s, #{y ∈ s | (chvatalGraph m n).Adj x y} ≤ k} (n - m - 1) := by
  refine ⟨fun s hs ↦ ?_, fun k hk ↦ ?_⟩
  · by_cases h : ∀ x ∈ s, m ≤ (x : ℕ)
    · obtain ⟨x, hx⟩ := hs
      refine ⟨x, hx, Nat.le_sub_one_of_lt (lt_of_lt_of_le (b := #s) ?_ ?_)⟩
      · exact card_lt_card (filter_ssubset.mpr ⟨x, hx, by simp⟩)
      · rw [← Fin.card_filter_le_val]
        exact card_le_card fun y hy ↦ mem_filter.mpr ⟨mem_univ _, h y hy⟩
    · push Not at h
      obtain ⟨x, hx, hxm⟩ := h
      refine ⟨x, hx, (card_filter_adj_le_degree x s).trans ?_⟩
      rw [chvatalGraph_degree_of_lt hxm (by omega)]
      omega
  · have h := le_chromaticNumber_iff_colorable.mp sub_le_chromaticNumber_chvatalGraph _
      (colorable_succ_of_forall_exists_card_le hk)
    omega

/-- For `2 * m < n`, Chvátal's graph needs exactly `n - m` colours. -/
@[simp]
theorem chromaticNumber_chvatalGraph (hmn : 2 * m < n) :
    (chvatalGraph m n).chromaticNumber = ↑(n - m) := by
  refine le_antisymm ?_ sub_le_chromaticNumber_chvatalGraph
  have hc := colorable_succ_of_forall_exists_card_le
    (isLeast_forall_exists_card_le_chvatalGraph hmn).1
  rwa [show n - m - 1 + 1 = n - m by omega, ← chromaticNumber_le_iff_colorable] at hc

/-- For `2 * m < n`, the independence number of Chvátal's graph is `m + 1`. -/
@[simp↓]
theorem indepNum_chvatalGraph (hmn : 2 * m < n) :
    (chvatalGraph m n).indepNum = m + 1 := by
  apply le_antisymm
  · have h := (add_le_add (sub_le_chromaticNumber_chvatalGraph (m := m) (n := n))
      (chvatalGraph m n)ᶜ.cliqueNum_le_chromaticNumber).trans
      chromaticNumber_add_chromaticNumber_compl_le
    rw [cliqueNum_compl, Fintype.card_fin] at h
    have : n - m + (chvatalGraph m n).indepNum ≤ n + 1 := by exact_mod_cast h
    omega
  · have hs : (chvatalGraph m n).IsIndepSet ({i | (i : ℕ) < m + 1} : Finset (Fin n)) := by
      simp only [isIndepSet_iff, Set.Pairwise, mem_coe, mem_filter, mem_univ, true_and,
        chvatalGraph_adj, Fin.ne_iff_vne]
      omega
    simpa only [Fin.card_filter_val_lt, min_eq_right (show m + 1 ≤ n by omega)] using
      hs.card_le_indepNum

end TauCeti
