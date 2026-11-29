/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.IncMatrix

/-!
# The unsigned incidence matrix of a graph

Mathlib's `SimpleGraph.incMatrix` has a column for each element of `Sym2 V`, and the columns
outside the edges of `G` are zero. The unsigned incidence matrix keeps only the columns at the
edges: it is the vertex-edge matrix `U` with `U_{x e} = 1` when `x ∈ e` and `0` otherwise.

## Main definitions

* `SimpleGraph.unsignedIncMatrix`: the vertex-edge incidence matrix with columns indexed by the
  edges.

## Main results

* `SimpleGraph.unsignedIncMatrix_apply`: `U_{x e} = 1` when `x ∈ e` and `0` otherwise.
-/

public section

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The unsigned incidence matrix of `G`: Mathlib's vertex-edge incidence matrix `incMatrix`
with its columns restricted to the edges of `G`. -/
def unsignedIncMatrix (R : Type*) [Zero R] [One R] : Matrix V G.edgeSet R :=
  (G.incMatrix R).submatrix id Subtype.val

/-- The unsigned incidence matrix is the restriction of `incMatrix` to the columns at the
edges. -/
theorem unsignedIncMatrix_def (R : Type*) [Zero R] [One R] :
    G.unsignedIncMatrix R = (G.incMatrix R).submatrix id Subtype.val :=
  (rfl)

/-- The entries of the unsigned incidence matrix are those of `incMatrix`. -/
theorem unsignedIncMatrix_apply_eq_incMatrix {R : Type*} [Zero R] [One R] (x : V)
    (e : G.edgeSet) : G.unsignedIncMatrix R x e = G.incMatrix R x e :=
  (rfl)

/-- The entry of the unsigned incidence matrix at a vertex `x` and an edge `e` is `1` when `x`
is an endpoint of `e` and `0` otherwise. -/
@[simp]
theorem unsignedIncMatrix_apply {R : Type*} [Zero R] [One R] (x : V) (e : G.edgeSet) :
    G.unsignedIncMatrix R x e = if x ∈ (e : Sym2 V) then 1 else 0 := by
  rw [unsignedIncMatrix_apply_eq_incMatrix, incMatrix_apply, Set.indicator_apply]
  simp [incidenceSet, e.property]

end SimpleGraph
