/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.ModelTheory.Graph.BoundedExtension
import TauCeti.ModelTheory.Infinitary.QuantifierRank

/-!
# Regression examples: quantifier rank and agreement under bounded extension

* The atom `Adj(x₀, x₁)` and `⊥` have rank `0`; `∀x ∃y Adj(x, y)` has rank `2`, and so has its
  image in infinitary logic; an implication of formulas of ranks `1` and `2` has rank `2`.
* `K₁` and `K₂` both have the extension property up to `0`, and they agree on every sentence of
  rank at most `1`; but they differ on `∃x ∃y Adj(x, y)`, of rank `2`, so the rank bound `d + 1`
  is sharp at `d = 0`.
* A graph with the full extension property satisfies exactly the sentences true in the Rado graph.
-/

open FirstOrder FirstOrder.Language SimpleGraph TauCeti

-- The atom `Adj(x₀, x₁)` has rank `0`.
example : (adj.boundedFormula₂ (&0) (&1) : Language.graph.BoundedFormula Empty 2).foRank = 0 := by
  simp [Relations.boundedFormula₂]

-- `⊥` has rank `0`.
example : (⊥ : Language.graph.Sentence).foRank = 0 := BoundedFormula.foRank_bot

-- `∀x ∃y Adj(x, y)` has rank `2`.
example : (∀' ∃' adj.boundedFormula₂ (&0) (&1) : Language.graph.Sentence).foRank = 2 := by
  simp [Relations.boundedFormula₂]

-- Its image in infinitary logic has ordinal rank `2`.
example :
    (BoundedFormula.toInf (ι := ℕ)
      (∀' ∃' adj.boundedFormula₂ (&0) (&1) : Language.graph.Sentence)).qrank = 2 := by
  simp [Relations.boundedFormula₂, one_add_one_eq_two]

-- An implication of formulas of ranks `1` and `2` has rank `2`, the larger rank, not their sum.
example :
    ((∃' adj.boundedFormula₂ (&0) (&0)).imp (∃' ∃' adj.boundedFormula₂ (&0) (&1)) :
      Language.graph.Sentence).foRank = 2 := by
  simp [Relations.boundedFormula₂]

-- `∃x ∃y Adj(x, y)` has rank `2`.
example : (∃' ∃' adj.boundedFormula₂ (&0) (&1) : Language.graph.Sentence).foRank = 2 := by
  simp [Relations.boundedFormula₂]

-- `K₁` and `K₂` have the extension property up to `0`: each has a vertex.
example : (⊤ : SimpleGraph (Fin 1)).HasExtensionPropertyUpTo 0 :=
  (hasExtensionPropertyUpTo_zero_iff _).mpr ⟨0⟩
example : (⊤ : SimpleGraph (Fin 2)).HasExtensionPropertyUpTo 0 :=
  (hasExtensionPropertyUpTo_zero_iff _).mpr ⟨0⟩

-- So `K₁` and `K₂` satisfy the same sentences of rank at most `1`.
example (φ : Language.graph.Sentence) (hφ : φ.foRank ≤ 1) :
    @Sentence.Realize Language.graph (Fin 1) (⊤ : SimpleGraph (Fin 1)).structure φ ↔
      @Sentence.Realize Language.graph (Fin 2) (⊤ : SimpleGraph (Fin 2)).structure φ :=
  realize_sentence_iff_of_hasExtensionPropertyUpTo ((hasExtensionPropertyUpTo_zero_iff _).mpr ⟨0⟩)
    ((hasExtensionPropertyUpTo_zero_iff _).mpr ⟨0⟩) φ hφ

-- `K₂` satisfies `∃x ∃y Adj(x, y)`.
example : @Sentence.Realize Language.graph (Fin 2) (⊤ : SimpleGraph (Fin 2)).structure
    (∃' ∃' adj.boundedFormula₂ (&0) (&1)) := by
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_rel₂, relMap_adj]
  exact ⟨0, 1, by decide⟩

-- `K₁` does not: the bound `d + 1` of rank agreement is sharp at `d = 0`.
example : ¬ @Sentence.Realize Language.graph (Fin 1) (⊤ : SimpleGraph (Fin 1)).structure
    (∃' ∃' adj.boundedFormula₂ (&0) (&1)) := by
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_rel₂, relMap_adj]
  rintro ⟨x, y, h⟩
  exact h.ne (Subsingleton.elim _ _)

-- A graph with the full extension property satisfies exactly the sentences true in the Rado
-- graph.
example {G : SimpleGraph ℕ} (hG : G.HasExtensionProperty) (φ : Language.graph.Sentence) :
    @Sentence.Realize Language.graph ℕ G.structure φ ↔
      @Sentence.Realize Language.graph ℕ radoGraph.structure φ :=
  realize_sentence_iff_of_hasExtensionPropertyUpTo (hG.hasExtensionPropertyUpTo φ.foRank)
    (hasExtensionProperty_radoGraph.hasExtensionPropertyUpTo _) φ (Nat.le_succ _)
