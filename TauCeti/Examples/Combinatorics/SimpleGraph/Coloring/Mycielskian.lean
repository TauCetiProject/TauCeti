/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.SimpleGraph.Coloring.Mycielskian

/-!
# Small Mycielskians

We count vertices, edges and colours for edgeless graphs and for the first steps of
Mycielski's construction starting from a single edge. The Mycielskian of the five-cycle
is the Grötzsch graph on eleven vertices. One more step gives a triangle-free graph
on twenty-three vertices with chromatic number five.

## References

* J. Mycielski, *Sur le coloriage des graphs*, Colloq. Math. 3 (1955), 161–162.
* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, pp. 129–130.
-/

open Finset SimpleGraph TauCeti

-- Only the apex remains when there are no vertices.
example :
    Fintype.card (Fin 0 ⊕ Fin 0 ⊕ Unit) = 1 ∧
    #(⊥ : SimpleGraph (Fin 0)).mycielskian.edgeFinset = 0 ∧
    (⊥ : SimpleGraph (Fin 0)).mycielskian.chromaticNumber = 1 := by
  simp

-- In the Mycielskian of K₁ the only edge joins the shadow to the apex.
example :
    Fintype.card (Fin 1 ⊕ Fin 1 ⊕ Unit) = 3 ∧
    #(⊤ : SimpleGraph (Fin 1)).mycielskian.edgeFinset = 1 ∧
    (⊤ : SimpleGraph (Fin 1)).mycielskian.Adj (.inr (.inl 0)) (.inr (.inr ())) ∧
    (⊤ : SimpleGraph (Fin 1)).mycielskian.chromaticNumber = 2 := by
  simp [↓card_edgeFinset_top_eq_card_choose_two, chromaticNumber_top, one_add_one_eq_two]

-- Each vertex of a nonempty edgeless graph contributes one shadow incident to the apex.
example (V : Type*) [Fintype V] [Nonempty V] :
    Fintype.card (V ⊕ V ⊕ Unit) = 2 * Fintype.card V + 1 ∧
    #(⊥ : SimpleGraph V).mycielskian.edgeFinset = Fintype.card V ∧
    (⊥ : SimpleGraph V).mycielskian.chromaticNumber = 2 := by
  simp [chromaticNumber_bot, two_mul, add_assoc, one_add_one_eq_two]

-- Starting from K₂ gives the five-cycle.
example :
    Fintype.card (Fin 2 ⊕ Fin 2 ⊕ Unit) = 5 ∧
    #(⊤ : SimpleGraph (Fin 2)).mycielskian.edgeFinset = 5 ∧
    (⊤ : SimpleGraph (Fin 2)).mycielskian.chromaticNumber = 3 := by
  simp only [card_edgeFinset_mycielskian, card_edgeFinset_top_eq_card_choose_two,
    chromaticNumber_mycielskian, chromaticNumber_top]
  decide

-- The next step gives the Grötzsch graph.
example :
    Fintype.card (Fin 5 ⊕ Fin 5 ⊕ Unit) = 11 ∧
    #(cycleGraph 5).mycielskian.edgeFinset = 20 ∧
    (cycleGraph 5).mycielskian.chromaticNumber = 4 :=
  ⟨by simp, card_edgeFinset_mycielskian_cycleGraph_five,
    chromaticNumber_mycielskian_cycleGraph_five⟩

-- The next order in the sequence 2, 5, 11, 23.
example : ∃ H : SimpleGraph (Fin 23), H.CliqueFree 3 ∧ H.chromaticNumber = 5 := by
  simpa using exists_cliqueFree_three_chromaticNumber_eq_of_two_le (k := 5) (by decide)
