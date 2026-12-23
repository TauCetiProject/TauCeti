/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Nat.Dist
public import TauCeti.Combinatorics.ElectricalNetwork.CommuteTime
import TauCeti.Combinatorics.ElectricalNetwork.Tree
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic

/-!
# Commute times on paths of arbitrary length

On a path with `m` unit edges, the total weight is `2m`. By the tree formulas, the resistance
between vertices `i` and `j` is the absolute difference of their labels, and the mean round trip
takes `2m` times that many steps. Between the endpoints these values are `m` and `2m²`,
including zero when the path has no edges.

See Levin and Peres, *Markov chains and mixing times*, second edition,
Proposition 10.7.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SimpleGraph

/-- The unit path on `m + 1` vertices has total weight `2m`. -/
@[simp high]
theorem totalWeight_unitNetwork_pathGraph (m : ℕ) :
    (pathGraph (m + 1)).unitNetwork.totalWeight = 2 * m := by
  simpa using (isTree_pathGraph_add_one m).totalWeight_unitNetwork

/-- On a unit path, the resistance between two vertices is the absolute difference of their
labels. -/
@[simp]
theorem effResistance_unitNetwork_pathGraph {m : ℕ} (i j : Fin (m + 1)) :
    (pathGraph (m + 1)).unitNetwork.effResistance i j = Nat.dist i j := by
  rw [(isTree_pathGraph_add_one m).effResistance_unitNetwork, dist_pathGraph]

/-- On a unit path with `m` edges, the mean round trip time between two vertices is `2m` times
the absolute difference of their labels. -/
theorem meanHittingTime_add_meanHittingTime_unitNetwork_pathGraph {m : ℕ} (i j : Fin (m + 1)) :
    (pathGraph (m + 1)).unitNetwork.walk.meanHittingTime (Measure.dirac i) {j} +
      (pathGraph (m + 1)).unitNetwork.walk.meanHittingTime (Measure.dirac j) {i} =
      2 * (m : ℝ≥0∞) * Nat.dist i j := by
  rw [(isTree_pathGraph_add_one m).meanHittingTime_add_meanHittingTime_unitNetwork,
    dist_pathGraph, Fintype.card_fin, Nat.add_sub_cancel]

end SimpleGraph
