/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Cone
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.SimplexBoundary
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere
import TauCeti.AlgebraicTopology.Sphere.Contractible

/-!
# The triangle and its boundary under simplicial collapse

The filled triangle is a cone and collapses to a vertex. Its boundary has no free pair,
so it cannot collapse to a vertex. The standard homeomorphism identifies the geometric
realization of the boundary with the circle, which is not contractible.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer (2008), §6.4,
  Definition 6.13 and Proposition 6.14, for simplicial collapse.
* J. P. May, *A Concise Course in Algebraic Topology*, University of Chicago Press (1999),
  Chapter 14, §§3–4, pp. 109–110, for the reduced homology of spheres and hence the
  noncontractibility of the circle.
-/

open AbstractSimplicialComplex PreAbstractSimplicialComplex

example : CollapsesTo (simplex (Finset.univ : Finset (Fin 3))) (point 0) :=
  collapsesTo_point_simplex (Finset.mem_univ _)

example (σ τ : Finset (Fin 3)) :
    ¬ IsFreePair (standardSuccSimplexBoundary 1).toPreAbstractSimplicialComplex σ τ := by
  rw [standardSuccSimplexBoundary_toPreAbstractSimplicialComplex]
  exact not_isFreePair_simplexBoundary _ _ _

example : ¬ Collapsible (standardSuccSimplexBoundary 1).toPreAbstractSimplicialComplex := by
  rw [standardSuccSimplexBoundary_toPreAbstractSimplicialComplex]
  refine not_collapsible_of_forall_not_isFreePair (not_isFreePair_simplexBoundary _)
    (σ := {0, 1}) (mem_simplexBoundary.mpr ?_) (by decide)
  exact ⟨by decide, by decide⟩

example : ¬ ContractibleSpace (Realization (standardSuccSimplexBoundary 1)) := by
  intro h
  exact TauCeti.not_contractibleSpace_sphere
    ((realizationStandardSuccSimplexBoundaryHomeomorphSphere 1).contractibleSpace_iff.mp h)
