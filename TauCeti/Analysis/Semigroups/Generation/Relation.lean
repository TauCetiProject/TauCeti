/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.Dissipative.Part
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips

/-!
# Generation by the part of a dissipative linear relation

Let `A` be a dissipative linear relation and `L` the closure of its domain. The part of
the graph closure in `L` consists of the pairs whose two entries belong to `L`. It is
single-valued even when `A` itself has a nontrivial vertical fibre.

`IsDissipativeRel.exists_contractionSemigroup_generator_graph_eq` identifies this part
as the graph of a contraction semigroup generator on `L` when a positive shift of the
graph closure has range containing `L`. The point is that density of the domain of
the part must be proved, since the second coordinates of the original pairs need
not belong to `L`.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*,
  Chapter 1, Theorem 4.3.
-/

public section

namespace TauCeti.Semigroups.IsDissipativeRel

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {A : Submodule ℝ (X × X)}

local notation "L" => Submodule.topologicalClosure (Submodule.map (LinearMap.fst ℝ X X) A)
local notation "G" => Submodule.comap (LinearMap.prodMap (Submodule.subtype L)
  (Submodule.subtype L)) (Submodule.topologicalClosure A)

/-- **Generation by a dissipative linear relation** (Ethier–Kurtz, Theorem 1.4.3).
If a positive shift of the graph closure covers the closure of the domain, there is
a strongly continuous contraction semigroup on that subspace whose generator graph
is exactly the part of the graph closure there. -/
theorem exists_contractionSemigroup_generator_graph_eq [CompleteSpace L]
    (hA : IsDissipativeRel A)
    {r : ℝ} (hr : 0 < r)
    (hrange : ∀ z ∈ L, ∃ x y : X, (x, y) ∈ A.topologicalClosure ∧ r • x - y = z) :
    ∃ S : ContractionSemigroup L, S.toStronglyContinuousSemigroup.generator.graph = G := by
  have hm := hA.isMDissipative_part hr hrange
  obtain ⟨S, hS⟩ := hm.exists_contractionSemigroup_generator_eq (hA.dense_domain_part hm)
  exact ⟨S, by rw [hS, hA.part_toLinearPMap_graph_eq]⟩

end TauCeti.Semigroups.IsDissipativeRel
