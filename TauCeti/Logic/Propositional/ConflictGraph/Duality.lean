/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import TauCeti.Logic.Propositional.ConflictGraph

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
theorem satisfiable_iff_exists_isClique (F : CNF V) :
    Satisfiable (F : Set (Clause V)) ↔ ∃ s ⊆ F.occurrences,
      (conflictGraph V)ᶜ.IsClique (s : Set _) ∧ s.card = F.card := by
  simpa only [Finset.subset_iff, CNF.mem_occurrences, SimpleGraph.isClique_compl] using
    satisfiable_iff_exists_isIndepSet F

/-- A CNF is satisfiable exactly when the conflict graph induced on its occurrences has a
vertex cover leaving one vertex per clause uncovered. -/
theorem satisfiable_iff_exists_isVertexCover (F : CNF V) :
    Satisfiable (F : Set (Clause V)) ↔ ∃ c : Finset F.occurrences,
      ((conflictGraph V).induce (F.occurrences : Set _)).IsVertexCover (c : Set _) ∧
        c.card + F.card = F.occurrences.card := by
  classical
  rw [satisfiable_iff_exists_isIndepSet]
  have indep_image (s : Finset F.occurrences) :
      ((conflictGraph V).induce (F.occurrences : Set _)).IsIndepSet (s : Set _) ↔
        (conflictGraph V).IsIndepSet (Subtype.val '' (s : Set F.occurrences)) := by
    rw [SimpleGraph.induce_eq_coe_induce_top]
    exact SimpleGraph.isIndepSet_induce (conflictGraph V)
  constructor
  · rintro ⟨s, hs, hi, hn⟩
    lift s to Finset F.occurrences using fun p hp ↦ CNF.mem_occurrences.mpr (hs p hp)
    refine ⟨sᶜ, ?_, ?_⟩
    · rwa [Finset.coe_compl, SimpleGraph.isVertexCover_compl, indep_image, ← Finset.coe_image]
    · rw [Finset.card_image_of_injective _ Subtype.val_injective] at hn
      simp [← hn]
  · rintro ⟨c, hc, hn⟩
    refine ⟨cᶜ.map (Function.Embedding.subtype _), fun _ hp ↦
      CNF.mem_occurrences.mp (Finset.property_of_mem_map_subtype _ hp), ?_, ?_⟩
    · rw [Finset.coe_map, Function.Embedding.coe_subtype, ← indep_image, Finset.coe_compl,
        SimpleGraph.isIndepSet_compl_iff_isVertexCover]
      exact hc
    · rw [Finset.card_map]
      apply Nat.add_left_cancel (n := c.card)
      simpa only [Finset.card_add_card_compl, Fintype.card_coe] using hn.symm

end TauCeti.Propositional
