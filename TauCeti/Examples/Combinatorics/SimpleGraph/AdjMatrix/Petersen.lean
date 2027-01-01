/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.ExpanderMixing
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.HoffmanColoring
import TauCeti.Combinatorics.SimpleGraph.Clique.Density
import TauCeti.Combinatorics.SimpleGraph.Coloring.Spectral
import TauCeti.Combinatorics.SimpleGraph.Kneser.ErdosKoRado
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Petersen

/-!
# The spectral bounds on the Petersen graph

The Petersen graph has the sorted adjacency spectrum `3, 1, 1, 1, 1, 1, -2, -2, -2, -2`
(`TauCeti.adjEigenvalues_petersenGraph`). This file evaluates the spectral bounds on it.

* The degree `3` occurs once, so the Petersen graph is connected.
* Cvetković's inertia bound: there are `6` nonnegative and `4` nonpositive eigenvalues, and the
  independence number is `4`, so the nonpositive half of the bound is attained.
* Hoffman's chromatic bound `χ ≥ 1 - λ₁ / λₙ = 5/2` shows that the Petersen graph is not
  `2`-colourable, and Wilf's bound `χ ≤ 1 + λ₁` shows that it is `4`-colourable.
* The expander mixing lemma with `β = 2` is attained by an independent set `S` of `4` vertices:
  `|e(S, S) - 3 · 4 · 4 / 10| = 24/5 = 2 √(16 · (3/5)²)`.
-/

open Finset SimpleGraph TauCeti

-- The degree `3` is a simple eigenvalue, so the Petersen graph has one connected component.
example : Nat.card petersenGraph.ConnectedComponent = 1 := by
  rw [← card_adjEigenvalues_eq_degree petersenGraph petersenGraph_card.2.1]
  have h (i : Fin (Fintype.card {s : Finset (Fin 5) | s.card = 2})) :
      petersenGraph.adjEigenvalues i = ((3 : ℕ) : ℝ) ↔ (i : ℕ) = 0 := by
    rw [adjEigenvalues_petersenGraph]
    split_ifs <;> norm_num [*]
  simp only [h]
  rw [petersenGraph_card.1]
  rfl

-- Cvetković's inertia bound: six eigenvalues are nonnegative, four are nonpositive.
example : #{i | 0 ≤ petersenGraph.adjEigenvalues i} = 6 ∧
    #{i | petersenGraph.adjEigenvalues i ≤ 0} = 4 := by
  have h0 (i : Fin (Fintype.card {s : Finset (Fin 5) | s.card = 2})) :
      0 ≤ petersenGraph.adjEigenvalues i ↔ (i : ℕ) ≤ 5 := by
    rw [adjEigenvalues_petersenGraph]
    split_ifs <;> norm_num [*]
  have h1 (i : Fin (Fintype.card {s : Finset (Fin 5) | s.card = 2})) :
      petersenGraph.adjEigenvalues i ≤ 0 ↔ 6 ≤ (i : ℕ) := by
    rw [adjEigenvalues_petersenGraph]
    split_ifs <;> norm_num [*] <;> omega
  simp only [h0, h1]
  rw [petersenGraph_card.1]
  exact ⟨rfl, rfl⟩

-- The independence number `4` attains the nonpositive half of Cvetković's bound.
example : petersenGraph.indepNum = 4 := indepNum_petersenGraph

-- Hoffman's bound: `λ₁ + (k - 1) λₙ = 3 - 2 (k - 1) ≤ 0` fails for `k = 2`.
example : ¬petersenGraph.Colorable 2 := fun h ↦ by
  have := largestEigenvalue_add_mul_smallestEigenvalue_nonpos petersenGraph h
  rw [petersenGraph_card.2.1.largestEigenvalue_eq, smallestEigenvalue_petersenGraph] at this
  norm_num at this

-- Wilf's bound: the Petersen graph is `⌊λ₁⌋ + 1 = 4`-colourable.
example : petersenGraph.Colorable 4 := by
  simpa [petersenGraph_card.2.1.largestEigenvalue_eq] using
    colorable_floor_largestEigenvalue_add_one petersenGraph

-- The expander mixing lemma with `β = 2` is an equality on the star of the point `0`, an
-- independent set of `4` vertices: both sides are `24/5`.
example : |(#(petersenGraph.interedges (kneserStar 2 0) (kneserStar 2 0)) : ℝ) -
      3 * #(kneserStar 2 (0 : Fin 5)) * #(kneserStar 2 (0 : Fin 5)) /
        Fintype.card {s : Finset (Fin 5) | s.card = 2}| = 24 / 5 ∧
    2 * √(#(kneserStar 2 (0 : Fin 5)) * #(kneserStar 2 (0 : Fin 5)) *
      (1 - #(kneserStar 2 (0 : Fin 5)) / Fintype.card {s : Finset (Fin 5) | s.card = 2}) *
      (1 - #(kneserStar 2 (0 : Fin 5)) / Fintype.card {s : Finset (Fin 5) | s.card = 2})) =
        24 / 5 := by
  have hS : #(kneserStar 2 (0 : Fin 5)) = 4 := card_kneserStar one_le_two 0
  have hI : petersenGraph.IsIndepSet (kneserStar 2 (0 : Fin 5)) := isIndepSet_kneserStar 0
  have hleft : |(#(petersenGraph.interedges (kneserStar 2 0) (kneserStar 2 0)) : ℝ) -
      3 * #(kneserStar 2 (0 : Fin 5)) * #(kneserStar 2 (0 : Fin 5)) /
        Fintype.card {s : Finset (Fin 5) | s.card = 2}| = 24 / 5 := by
    rw [interedges_self_eq_empty_iff.2 hI, hS, petersenGraph_card.1]
    norm_num
  have heq := hI.abs_card_interedges_self_sub_eq (d := 3) (β := 2) (by norm_num) (by
    rw [hS, petersenGraph_card.1]
    norm_num)
  exact ⟨hleft, heq.symm.trans hleft⟩

-- The hypothesis of the expander mixing lemma holds with `β = 2`.
example : ∀ i : Fin (Fintype.card {s : Finset (Fin 5) | s.card = 2}), (i : ℕ) ≠ 0 →
    |petersenGraph.adjEigenvalues i| ≤ 2 := fun _ hi ↦
  nontrivialSpectralRadius_petersenGraph ▸ abs_adjEigenvalues_le_nontrivialSpectralRadius _ hi
