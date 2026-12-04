/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import TauCeti.Combinatorics.SimpleGraph.Cohomology.Basic

/-!
# The edge differential and unit divergence on a simple graph

`SimpleGraph.unitDivergence` sums an additive `1`-cochain over the darts leaving a vertex.
It uses `SimpleGraph.oneCochains` with coefficients tagged by `Multiplicative`.
For the tail-minus-head coboundary, `SimpleGraph.unitDivergence_inv_coboundary_eq_lapMatrix_mulVec`
identifies the resulting operator with `SimpleGraph.lapMatrix` acting on the potential,
using `SimpleGraph.lapMatrix_mulVec_apply'`.

See A. Besser, *p-adic heights and Vologodsky integration*, Definitions 4.1–4.3,
https://arxiv.org/abs/1711.06957v1.
-/

public section

open scoped BigOperators Matrix

namespace SimpleGraph

variable {V A R : Type*} (G : SimpleGraph V)

/-- The unit-length divergence of an additive cochain `c` sums its values on the outgoing
darts at each vertex `v` of a locally finite simple graph. -/
def unitDivergence [AddCommGroup A] [G.LocallyFinite]
    (c : G.oneCochains (Multiplicative A)) (v : V) : A :=
  ∑ w : G.neighborSet v, ((c : G.Dart → Multiplicative A) (G.dartOfNeighborSet v w)).toAdd

/-- At `v`, unit divergence sums `c` on the darts from `v` to each of its neighbors. -/
@[simp] theorem unitDivergence_apply [AddCommGroup A] [G.LocallyFinite]
    (c : G.oneCochains (Multiplicative A)) (v : V) :
    G.unitDivergence c v =
      ∑ w : G.neighborSet v, ((c : G.Dart → Multiplicative A) (G.dartOfNeighborSet v w)).toAdd :=
  (rfl)

/-- On a finite simple graph, the unit divergence of the tail-minus-head coboundary of `f`
is the Laplacian applied to `f`. The tail-minus-head cochain is the inverse of
`SimpleGraph.coboundary`, which uses the head-minus-tail convention. -/
theorem unitDivergence_inv_coboundary_eq_lapMatrix_mulVec
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [NonAssocRing R] (f : V → R) :
    G.unitDivergence (G.coboundary (Multiplicative R) (fun v ↦ Multiplicative.ofAdd (f v)))⁻¹ =
      G.lapMatrix R *ᵥ f := by
  funext v
  have hsum : (∑ w ∈ G.neighborFinset v, (f v - f w)) =
      ∑ w : G.neighborSet v, (f v - f w) :=
    Finset.sum_subtype (G.neighborFinset v) (G.mem_neighborFinset (v := v)) (fun w ↦ f v - f w)
  rw [G.lapMatrix_mulVec_apply', hsum, unitDivergence_apply]
  apply Finset.sum_congr rfl
  intro w _
  simp only [Subgroup.coe_inv, Pi.inv_apply, coboundary_apply, inv_div, toAdd_div, toAdd_ofAdd,
    dartOfNeighborSet_toProd]

end SimpleGraph
