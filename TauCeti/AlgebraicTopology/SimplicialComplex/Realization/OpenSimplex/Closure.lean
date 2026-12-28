/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic

/-!
# The closure of an open simplex of a realization

In the realization of a simplicial complex, the closed simplex on a face `σ` is the closure of its
open simplex, the set of points whose barycentric support is `σ`: they are a closed cell and its
open cell in the CW structure of the realization. So a condition closed in the closed simplex, such
as the sign of a continuous nonvanishing Jacobian, can be checked on the open simplex.

## Main results

* `AbstractSimplicialComplex.closure_setOf_support_eq`: the closure of the open simplex of a face
  is the closed simplex.
-/

public section

open Set Topology TauCeti.SetLike

namespace AbstractSimplicialComplex

variable {ι : Type*}

/-- The closure in the realization of the open simplex of a face `σ`, the points with barycentric
support `σ`, is the closed simplex on `σ`. -/
theorem closure_setOf_support_eq (K : AbstractSimplicialComplex ι) (σ : Face K) :
    closure {x : Realization K | x.val.support = σ.val} = range (faceInclusion K σ) := by
  -- The CW structure of the realization is built from an order of the vertices.
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let := realizationCWComplex K
  have hcard : σ.val.card = σ.val.card - 1 + 1 :=
    (Nat.sub_add_cancel (Finset.card_pos.2 (K.isRelLowerSet_faces.prop_of_mem σ.property))).symm
  have h := RelCWComplex.closure_openCell_eq_closedCell
    (j := (realizationCellEquiv K (σ.val.card - 1)).symm ⟨σ, hcard⟩)
  rw [openCell_realizationCellEquiv_symm, closedCell_realizationCellEquiv_symm] at h
  rw [h]
  ext x
  exact (mem_range_faceInclusion_iff K σ x).symm

end AbstractSimplicialComplex
