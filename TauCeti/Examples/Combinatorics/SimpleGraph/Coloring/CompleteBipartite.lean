/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.SimpleGraph.Coloring.Brooks.Equality
import TauCeti.Combinatorics.SimpleGraph.Coloring.CompleteBipartite
import TauCeti.Combinatorics.SimpleGraph.Coloring.Degeneracy

/-!
# Colouring small complete bipartite graphs

The star `K_{1,5}` has a vertex of degree five, so the greedy bound allows six colours. Every
nonempty set of its vertices contains a vertex with at most one neighbour in the set, so the
Szekeres–Wilf bound already gives two colours, which is its chromatic number.

The graph `K_{3,3}` is connected and cubic, and it is neither complete nor an odd cycle. So
Brooks' theorem colours it with three colours, although two suffice.

The chromatic index of `K_{a,b}` is `max a b`; the examples `K_{1,5}`, `K_{2,3}`, `K_{3,3}` and
`K_{2,4}` have chromatic indices `5`, `3`, `3` and `4`.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, 1976, Exercise 8.1.5,
  Theorem 8.4 and §6.1.
-/

open Finset SimpleGraph

/-! ### The star `K_{1,5}` -/

-- Every nonempty set of vertices of the star contains a vertex with at most one neighbour in it,
-- and one is the least such bound.
example : IsLeast {k : ℕ | ∀ s : Finset (Fin 1 ⊕ Fin 5), s.Nonempty →
    ∃ x ∈ s, #{y ∈ s | (completeBipartiteGraph (Fin 1) (Fin 5)).Adj x y} ≤ k} 1 := by
  simpa using isLeast_forall_exists_card_le_completeBipartiteGraph (α := Fin 1) (β := Fin 5)

-- The Szekeres–Wilf bound gives two colours, while the greedy bound `Δ + 1` is six.
example : (completeBipartiteGraph (Fin 1) (Fin 5)).Colorable 2 ∧
    (completeBipartiteGraph (Fin 1) (Fin 5)).maxDegree + 1 = 6 ∧
    (completeBipartiteGraph (Fin 1) (Fin 5)).chromaticNumber = 2 := by
  refine ⟨?_, by simp, CompleteBipartiteGraph.chromaticNumber⟩
  have h := (isLeast_forall_exists_card_le_completeBipartiteGraph (α := Fin 1) (β := Fin 5)).1
  simpa using colorable_succ_of_forall_exists_card_le h

/-! ### The utility graph `K_{3,3}` -/

-- `K_{3,3}` meets the hypotheses of Brooks' theorem, which colours it with `Δ = 3` colours,
-- while its chromatic number is two.
example : (completeBipartiteGraph (Fin 3) (Fin 3)).Connected ∧
    completeBipartiteGraph (Fin 3) (Fin 3) ≠ ⊤ ∧
    ¬(completeBipartiteGraph (Fin 3) (Fin 3)).IsOddCycle ∧
    (completeBipartiteGraph (Fin 3) (Fin 3)).maxDegree = 3 ∧
    (completeBipartiteGraph (Fin 3) (Fin 3)).Colorable 3 ∧
    (completeBipartiteGraph (Fin 3) (Fin 3)).chromaticNumber = 2 := by
  have hc := connected_completeBipartiteGraph (Fin 3) (Fin 3)
  -- Two vertices on the same side are not adjacent.
  have ht : completeBipartiteGraph (Fin 3) (Fin 3) ≠ ⊤ := fun h ↦ by
    simpa using congrArg (fun G ↦ G.Adj (.inl 0) (.inl 1)) h
  -- An odd cycle has an odd number of vertices, and `K_{3,3}` has six.
  have ho : ¬(completeBipartiteGraph (Fin 3) (Fin 3)).IsOddCycle := fun h ↦ by
    have h6 := h.odd_natCard
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin] at h6
    exact Nat.not_odd_iff_even.mpr (by decide) h6
  have hΔ : (completeBipartiteGraph (Fin 3) (Fin 3)).maxDegree = 3 := by simp
  exact ⟨hc, ht, ho, hΔ, hΔ ▸ hc.colorable_maxDegree ht ho,
    CompleteBipartiteGraph.chromaticNumber⟩

/-! ### Chromatic indices -/

example : (completeBipartiteGraph (Fin 1) (Fin 5)).chromaticIndex = 5 := by
  simp

example : (completeBipartiteGraph (Fin 2) (Fin 3)).chromaticIndex = 3 := by
  simp

example : (completeBipartiteGraph (Fin 3) (Fin 3)).chromaticIndex = 3 := by
  simp

example : (completeBipartiteGraph (Fin 2) (Fin 4)).chromaticIndex = 4 := by
  simp
