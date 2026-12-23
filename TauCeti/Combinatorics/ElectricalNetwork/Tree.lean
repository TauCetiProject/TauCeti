/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.ElectricalNetwork.CommuteTime
import TauCeti.Combinatorics.SimpleGraph.DistMatrix

/-!
# Effective resistance and commute times in a tree

In the unit network of a finite tree, in which every edge has conductance `1`, the effective
resistance between two vertices is their distance in the tree: a unit current from `x` to `y`
flows along the path from `x` to `y` and meets one unit resistor on each of its edges.

With `L` the Laplacian and `D` the distance matrix of the tree, the potential
`W = (D e_y - D e_x) / 2`, that is `W u = (dist(u, y) - dist(u, x)) / 2`, satisfies
`L W = e_x - e_y`, because `L D = τ 𝟙ᵀ - 2 I` with `τ = (2 - d(u))_u`
(`SimpleGraph.IsTree.lapMatrix_mul_distMatrix`). So `W` is, up to a constant, the voltage of the
unit current from `x` to `y`, and `W x - W y = dist(x, y)`.

## Main results

* `SimpleGraph.IsTree.effResistance_unitNetwork`: in the unit network of a tree, the effective
  resistance between `x` and `y` is `G.dist x y`.
* `SimpleGraph.IsTree.totalWeight_unitNetwork` and
  `SimpleGraph.IsTree.meanHittingTime_add_meanHittingTime_unitNetwork`: a unit tree on `n` vertices
  has total weight `2(n - 1)`. Multiplying by the distance gives the mean round trip time.

## References

* R. B. Bapat, *Graphs and Matrices*, 2nd ed., Springer Universitext (2014), Corollary 4.10, p. 53,
  and (10.3), p. 133.
* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition,
  Proposition 10.7 (commute time identity).
-/

public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Resistance in a tree is distance.** In the unit network of a finite tree `G`, the effective
resistance between two vertices is their distance in `G`. -/
theorem IsTree.effResistance_unitNetwork (hG : G.IsTree) (x y : V) :
    G.unitNetwork.effResistance x y = G.dist x y := by
  have hL : G.unitNetwork.laplacian *ᵥ
      ((1 / 2 : ℝ) • G.distMatrix *ᵥ (Pi.single y 1 - Pi.single x 1)) =
        Pi.single x 1 - Pi.single y 1 := by
    rw [laplacian_unitNetwork, mulVec_smul, mulVec_mulVec, hG.lapMatrix_mul_distMatrix, sub_mulVec,
      vecMulVec_mulVec, smul_mulVec, one_mulVec]
    ext u
    simp
  rw [← G.unitNetwork.sub_eq_effResistance_of_laplacian_mulVec_eq
    (by rw [graph_unitNetwork]; exact hG.connected.preconnected) hL]
  simp [mulVec_sub, G.dist_comm (u := y)]
  ring

omit [DecidableEq V] in
/-- The unit network of a finite tree on `n` vertices has total weight `2(n - 1)`, twice its
number of edges. -/
theorem IsTree.totalWeight_unitNetwork (hG : G.IsTree) :
    G.unitNetwork.totalWeight = 2 * (Fintype.card V - 1 : ℕ) := by
  rw [G.totalWeight_unitNetwork, ← hG.card_edgeFinset, Nat.add_sub_cancel]

open MeasureTheory
open scoped ENNReal

omit [DecidableEq V] in
/-- In a finite unit tree, the mean round trip time between two vertices is twice the number
of edges times the distance between them. -/
theorem IsTree.meanHittingTime_add_meanHittingTime_unitNetwork
    [MeasurableSpace V] [MeasurableSingletonClass V] (hG : G.IsTree) (x y : V) :
    G.unitNetwork.walk.meanHittingTime (Measure.dirac x) {y} +
      G.unitNetwork.walk.meanHittingTime (Measure.dirac y) {x} =
      2 * (Fintype.card V - 1 : ℕ) * (G.dist x y : ℝ≥0∞) := by
  classical
  rw [G.unitNetwork.meanHittingTime_add_meanHittingTime
    (by simpa using hG.connected.preconnected), hG.totalWeight_unitNetwork,
    hG.effResistance_unitNetwork]
  simp

end SimpleGraph
