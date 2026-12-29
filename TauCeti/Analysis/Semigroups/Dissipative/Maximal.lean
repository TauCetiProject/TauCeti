/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.Dissipative.Relation

/-!
# Maximality among dissipative linear relations

An m-dissipative operator has no proper dissipative linear relation extending its graph.
In particular, the generator of a strongly continuous contraction semigroup on a real
Banach space is maximal among dissipative linear relations. The extensions are allowed
to be multivalued: maximality concerns submodules of the product space, rather than only
partial linear maps.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*,
  Chapter 1, Proposition 4.1.
-/

public section

namespace TauCeti.Semigroups

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The graph of an m-dissipative operator is maximal among dissipative linear relations.
This holds without completeness or density of the domain. -/
theorem IsMDissipative.maximal_isDissipativeRel_graph {A : X →ₗ.[ℝ] X}
    (hA : IsMDissipative A) : Maximal IsDissipativeRel A.graph := by
  refine ⟨isDissipativeRel_graph_iff.mpr hA.isDissipative, fun B hB hAB => ?_⟩
  obtain ⟨lambda, hlambda, hrange⟩ := hA.exists_smul_sub_surjective
  have hsurj : Function.Surjective (A.graphSmulSub lambda) := by
    rwa [← Set.range_eq_univ, A.range_graphSmulSub, Set.range_eq_univ]
  simp only [Function.Surjective, LinearPMap.graphSmulSub_apply] at hsurj
  exact (hB.eq_of_le_of_surjective hAB hlambda hsurj).le

/-- The generator of a strongly continuous contraction semigroup on a real Banach space is
maximal among dissipative multivalued linear operators (Ethier--Kurtz, Proposition 1.4.1). -/
theorem ContractionSemigroup.maximal_isDissipativeRel_generator_graph [CompleteSpace X]
    (S : ContractionSemigroup X) :
    Maximal IsDissipativeRel S.toStronglyContinuousSemigroup.generator.graph :=
  S.isMDissipative_generator.maximal_isDissipativeRel_graph

end TauCeti.Semigroups
