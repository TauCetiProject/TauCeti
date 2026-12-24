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

This checks the triangle case from GeometricTopology §11.5. The filled triangle is a cone
and collapses to a vertex. Its boundary has no free pair, cannot collapse to a vertex, and
has noncontractible realization by the standard simplex-boundary homeomorphism to the circle.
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
  letI := h
  exact TauCeti.not_contractibleSpace_sphere
    (realizationStandardSuccSimplexBoundaryHomeomorphSphere 1).symm.contractibleSpace
