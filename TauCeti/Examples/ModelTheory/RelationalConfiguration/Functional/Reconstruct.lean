/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.ModelTheory.RelationalConfiguration.Functional.Reconstruct
import Mathlib.ModelTheory.Graph

/-!
# Graph axioms and reconstruction for a constant symbol

In the language of one constant symbol, the code whose graph relation is empty is not a model of
the graph axioms (totality fails), while the graph code of the table with value `3` is, and the
reconstruction of its decoded structure interprets the constant by `3`. In the relational language
of graphs every code models the graph axioms.
-/

open FirstOrder FirstOrder.Language TauCeti RelationalConfiguration FunctionalConfiguration

-- The all-false code of the constant language does not model the graph axioms: the constant has
-- no value.
example (a : (constantsOn Unit).Constants) :
    ¬@Theoryω.Model _ (graphAxioms (Set.univ : Set (Σ k, (constantsOn Unit).Functions k))) ℕ
      (RelationalConfiguration.mk fun _ => false :
        RelationalConfiguration (constantsOn Unit).graphLanguage ℕ).toStructure := by
  rw [← isGraphCode_iff_model_graphAxioms]
  intro h
  obtain ⟨y, hy, -⟩ := isGraphCode_iff.1 h a ![]
  simp at hy

-- The graph code of the table with value `3` models the graph axioms, and the reconstruction of
-- its decoded structure interprets the constant by `3`.
example (a : (constantsOn Unit).Constants) :
    let F : FunctionalConfiguration (constantsOn Unit) ℕ :=
      FunctionalConfiguration.mk (fun _ => 3) (RelationalConfiguration.mk fun _ => false)
    @Theoryω.Model _ (graphAxioms (Set.univ : Set (Σ k, (constantsOn Unit).Functions k))) ℕ
        (graphCode F).toStructure ∧
      (@reconstructStructure _ ℕ (graphCode F).toStructure _).funMap a ![] = 3 := by
  intro F
  refine ⟨isGraphCode_iff_model_graphAxioms.1 (isGraphCode_graphCode F), ?_⟩
  rw [← toStructure_ofGraphCode ⟨graphCode F, isGraphCode_graphCode F⟩, ofGraphCode_graphCode]
  simp [F]

-- In the relational language of graphs, every code models the graph axioms.
example (c : RelationalConfiguration Language.graph.graphLanguage ℕ) :
    @Theoryω.Model _ (graphAxioms (Set.univ : Set (Σ k, Language.graph.Functions k))) ℕ
      c.toStructure :=
  isGraphCode_iff_model_graphAxioms.1 (isGraphCode_of_isRelational c)
