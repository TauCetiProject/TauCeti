/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.RelationalConfiguration
public import TauCeti.ModelTheory.Graph.Random
public import TauCeti.ModelTheory.RelationalConfiguration.ModelsOf
import TauCeti.ModelTheory.Scott.RandomGraph

/-!
# The random-graph model class

On `ℕ`, the configurations satisfying the conjunction of the simple-graph and extension axioms
are exactly the codes of graphs isomorphic to the Rado graph.
-/

public section

open FirstOrder FirstOrder.Language

namespace TauCeti.RelationalConfiguration

/-- The model class of the conjunction of the simple-graph and extension axioms is exactly the
graph coding of the Rado isomorphism class. -/
theorem modelsOf_randomGraphSentence :
    modelsOf randomGraphSentence =
      SimpleGraph.toRelationalConfiguration '' {G : SimpleGraph ℕ | Nonempty (G ≃g radoGraph)} := by
  ext c
  simp only [mem_modelsOf, realize_randomGraphSentence_iff,
    Theory.randomGraph_model_iff_exists_simpleGraph, Set.mem_image, Set.mem_ofPred_eq,
    nonempty_iso_radoGraph_iff]
  refine exists_congr fun G => ?_
  have hstructure : equivStructure G.toRelationalConfiguration = equivStructure c ↔
      G.toRelationalConfiguration = c := equivStructure.injective.eq_iff
  simp only [equivStructure_apply, G.toStructure_toRelationalConfiguration] at hstructure
  rw [hstructure, and_comm]

end TauCeti.RelationalConfiguration
