/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.VertexCover
public import TauCeti.Logic.Propositional.ConflictGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic

/-!
# Cliques and vertex covers for clause occurrences

A satisfying choice of one literal per clause gives a clique in the complement of the conflict
graph. The unchosen occurrences cover every edge of the conflict graph induced on the formula.
-/

public section

namespace TauCeti.Propositional

variable {V : Type*}

/-- A CNF is satisfiable exactly when the complement of the conflict graph contains a clique
of occurrences with as many vertices as there are clauses. -/
theorem satisfiable_iff_exists_isNClique (F : CNF V) :
    Satisfiable (F : Set (Clause V)) ↔ ∃ s ⊆ F.occurrences,
      (conflictGraph V)ᶜ.IsNClique F.card s := by
  simpa only [SimpleGraph.isNClique_compl] using satisfiable_iff_exists_isNIndepSet F

/-- A CNF is satisfiable exactly when the conflict graph induced on its occurrences has a
vertex cover leaving one vertex per clause uncovered. -/
theorem satisfiable_iff_exists_isVertexCover (F : CNF V) :
    Satisfiable (F : Set (Clause V)) ↔ ∃ c : Finset F.occurrences,
      ((conflictGraph V).induce (F.occurrences : Set _)).IsVertexCover (c : Set _) ∧
        c.card + F.card = F.occurrences.card := by
  rw [satisfiable_iff_exists_isNIndepSet]
  simpa only [Finset.coe_subset, Finset.coe_sort_coe, Fintype.card_coe] using
    ((conflictGraph V).exists_isNIndepSet_induce_iff (F.occurrences : Set _) F.card).symm.trans
      (SimpleGraph.exists_isNIndepSet_iff_exists_isVertexCover _ _)

end TauCeti.Propositional
