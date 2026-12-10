/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Polyhedron
public import TauCeti.Analysis.Normed.Affine.Simplex
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Convex.Combination
import TauCeti.LinearAlgebra.AffineSpace.Simplex.AffineBasis
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Lipschitz domains of full-dimensional simplices

The topological interior of a full-dimensional simplex of positive dimension is a
Lipschitz domain. In particular the Sobolev trace theorem applies on a simplicial cell.
Every closed facet lies in the frontier of this domain.

## References

* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, §1.2.1.
-/

public section

open Set Module

namespace Affine.Simplex

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {n : ℕ}

/-- The interior of a full-dimensional simplex of dimension n + 1 is a Lipschitz domain
with n-dimensional Euclidean tangential charts. -/
theorem isLipschitzDomain_interior_closedInterior (K : Simplex ℝ F (n + 1))
    (hF : finrank ℝ F = n + 1) :
    (interior K.closedInterior).IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) := by
  let b := K.affineBasis (K.affineSpan_eq_top hF)
  have hb : interior K.closedInterior = {x | ∀ i, 0 < b.coord i x} := by
    rw [← convexHull_eq_closedInterior, ← K.coe_affineBasis (K.affineSpan_eq_top hF)]
    exact b.interior_convexHull
  rw [hb]
  exact TauCeti.isLipschitzDomain_setOf_forall_affineMap_pos hF b.coord

/-- Every closed facet of a full-dimensional simplex of positive dimension lies in
the frontier of the topological interior of the closed simplex. -/
theorem closedInterior_faceOpposite_subset_frontier_interior_closedInterior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Simplex ℝ E (n + 1)) (hE : finrank ℝ E = n + 1) (i : Fin (n + 2)) :
    (K.faceOpposite i).closedInterior ⊆ frontier (interior K.closedInterior) := by
  rw [isOpen_interior.frontier_eq,
    K.convex_closedInterior.closure_interior_eq_closure_of_nonempty_interior
      (K.interior_closedInterior_nonempty hE),
    K.isCompact_closedInterior.isClosed.closure_eq,
    K.interior_closedInterior (K.affineSpan_eq_top hE), K.closedInterior_sdiff_interior]
  exact subset_iUnion (fun j ↦ (K.faceOpposite j).closedInterior) i

end Affine.Simplex
