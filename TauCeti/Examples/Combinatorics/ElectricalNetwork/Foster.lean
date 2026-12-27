/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
public import TauCeti.Combinatorics.ElectricalNetwork.Bridge
public import TauCeti.Combinatorics.ElectricalNetwork.Complete
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.EffectiveResistance
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.HitBefore
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.HittingTime

/-!
# Foster's theorem and the resistance of bridges on small networks

Checks of Foster's theorem `∑ x, ∑ y, c(x, y) R(x ↔ y) = 2 (n - 1)` on a connected network with
`n` vertices (`TauCeti.ElectricalNetwork.sum_cond_mul_effResistance`), and of the resistance of a
bridge, `c(x, y) R(x ↔ y) = 1` (`TauCeti.ElectricalNetwork.cond_mul_effResistance_eq_one_iff`).
Each sum below is computed from the effective resistances of the edges, without Foster's theorem.

* On the path `0 — 1 — 2` with conductances `1` and `2`, both edges are bridges, so
  `R(0 ↔ 1) = 1` and `R(1 ↔ 2) = 1 / 2`. Each edge contributes `c(e) R(e) = 1`, and the double sum
  is `4 = 2 (3 - 1)`: a tree on `n` vertices has `n - 1` edges.
* On the triangle with unit conductances every pair has `R = 2 / 3`, so the double sum is
  `6 · 2 / 3 = 4 = 2 (3 - 1)`. Since `c(0, 2) R(0 ↔ 2) = 2 / 3 < 1`, the edge `02` is not a
  bridge.
* On one vertex, with or without a loop, both sides of Foster's theorem are `0`.
* Connectivity is needed for Foster's theorem and for the bridge characterization: on two vertices
  with no edge, the double sum is the junk value `0`, while `2 (n - 1) = 2`. The pair `01` is a
  bridge there, vacuously, but `c(0, 1) R(0 ↔ 1) = 0`.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Exercise 2.65.
-/

public section

open Finset

namespace TauCeti.Examples.ElectricalNetworkFoster

open TauCeti ElectricalNetwork
open ElectricalNetworkHitBefore (pathNetwork pathNetwork_cond)
open ElectricalNetworkCommuteTime (unitTriangle unitTriangle_cond unitTriangle_preconnected
  effResistance_unitTriangle)
open ElectricalNetworkHittingTime (noEdge noEdge_cond)
open ElectricalNetworkEffectiveResistance (pathNetwork_preconnected)

/-! ### A path with unequal conductances -/

/-- The edge `01` of the path `0 — 1 — 2` is a bridge: without it, `0` is isolated. -/
theorem isBridge_pathNetwork_zero_one : pathNetwork.graph.IsBridge s(0, 1) := by
  rw [SimpleGraph.isBridge_iff]
  have h0 (v : Fin 3) : ¬(pathNetwork.graph.deleteEdges {s(0, 1)}).Adj 0 v := by
    fin_cases v <;> simp [SimpleGraph.deleteEdges_adj, graph_adj, pathNetwork_cond]
  rintro ⟨p⟩
  cases p with
  | cons h _ => exact h0 _ h

/-- The edge `12` of the path `0 — 1 — 2` is a bridge: without it, `2` is isolated. -/
theorem isBridge_pathNetwork_one_two : pathNetwork.graph.IsBridge s(1, 2) := by
  rw [SimpleGraph.isBridge_iff]
  have h2 (v : Fin 3) : ¬(pathNetwork.graph.deleteEdges {s(1, 2)}).Adj 2 v := by
    fin_cases v <;> simp [SimpleGraph.deleteEdges_adj, graph_adj, pathNetwork_cond]
  intro hr
  obtain ⟨p⟩ := hr.symm
  cases p with
  | cons h _ => exact h2 _ h

/-- The bridge `01` of conductance `1` has resistance `R(0 ↔ 1) = 1`. -/
theorem effResistance_pathNetwork_zero_one : pathNetwork.effResistance 0 1 = 1 := by
  rw [pathNetwork.effResistance_eq_inv_of_isBridge pathNetwork_preconnected
    isBridge_pathNetwork_zero_one]
  simp [pathNetwork_cond]

/-- The bridge `12` of conductance `2` has resistance `R(1 ↔ 2) = 1 / 2`. -/
theorem effResistance_pathNetwork_one_two : pathNetwork.effResistance 1 2 = 1 / 2 := by
  rw [pathNetwork.effResistance_eq_inv_of_isBridge pathNetwork_preconnected
    isBridge_pathNetwork_one_two]
  simp [pathNetwork_cond]

/-- **Foster's theorem on a tree**: on the path `0 — 1 — 2` with conductances `1` and `2`, each of
the two edges has `c(e) R(e) = 1`, so `∑ x, ∑ y, c(x, y) R(x ↔ y) = 4 = 2 (3 - 1)`. -/
theorem sum_cond_mul_effResistance_pathNetwork :
    ∑ x, ∑ y, pathNetwork.cond x y * pathNetwork.effResistance x y = 4 := by
  simp only [Fin.sum_univ_three, pathNetwork_cond, effResistance_self]
  rw [pathNetwork.effResistance_comm 1 0, pathNetwork.effResistance_comm 2 1,
    effResistance_pathNetwork_zero_one, effResistance_pathNetwork_one_two]
  norm_num

/-! ### The unit triangle -/

/-- **Foster's theorem on the unit triangle**: every pair of distinct vertices has `R = 2 / 3`, so
`∑ x, ∑ y, c(x, y) R(x ↔ y) = 6 · 2 / 3 = 4 = 2 (3 - 1)`. -/
theorem sum_cond_mul_effResistance_unitNetwork_top :
    ∑ x, ∑ y, (⊤ : SimpleGraph (Fin 3)).unitNetwork.cond x y *
      (⊤ : SimpleGraph (Fin 3)).unitNetwork.effResistance x y = 4 := by
  simp [Fin.sum_univ_three, SimpleGraph.unitNetwork_cond,
    SimpleGraph.effResistance_unitNetwork_top]
  norm_num

/-- The edge `02` of the unit triangle is not a bridge, since `c(0, 2) R(0 ↔ 2) = 2 / 3 < 1`. -/
theorem not_isBridge_unitTriangle : ¬unitTriangle.graph.IsBridge s(0, 2) := by
  rw [← unitTriangle.cond_mul_effResistance_eq_one_iff unitTriangle_preconnected,
    effResistance_unitTriangle, unitTriangle_cond]
  norm_num

/-! ### One vertex -/

/-- On one vertex, with or without a loop, both sides of Foster's theorem vanish: the double sum
has the single term `c(0, 0) R(0 ↔ 0) = 0`, and `2 (1 - 1) = 0`. -/
theorem sum_cond_mul_effResistance_fin_one (N : ElectricalNetwork (Fin 1)) :
    ∑ x, ∑ y, N.cond x y * N.effResistance x y = 0 ∧
      2 * ((Fintype.card (Fin 1) : ℝ) - 1) = 0 := by
  simp

/-! ### Connectivity is needed -/

/-- **Connectivity is needed for Foster's theorem**: on two vertices with no edge the double sum is
`0`, while `2 (n - 1) = 2`. -/
theorem sum_cond_mul_effResistance_noEdge :
    ∑ x, ∑ y, noEdge.cond x y * noEdge.effResistance x y = 0 ∧
      2 * ((Fintype.card (Fin 2) : ℝ) - 1) = 2 := by
  constructor
  · simp
  · norm_num

/-- **Preconnectedness is needed in the bridge characterization**
(`TauCeti.ElectricalNetwork.cond_mul_effResistance_eq_one_iff`): on two vertices with no edge,
`01` is a bridge because `0` and `1` are not joined at all, but `c(0, 1) R(0 ↔ 1) = 0`. The junk
values still give `R(0 ↔ 1) = 0 = c(0, 1)⁻¹`, so this does not break
`TauCeti.ElectricalNetwork.effResistance_eq_inv_of_isBridge`. -/
theorem isBridge_noEdge_and_cond_mul_effResistance_eq_zero :
    noEdge.graph.IsBridge s(0, 1) ∧ noEdge.cond 0 1 * noEdge.effResistance 0 1 = 0 := by
  refine ⟨SimpleGraph.IsBridge.of_not_reachable fun hr => ?_, by simp⟩
  obtain ⟨p⟩ := hr
  cases p with
  | cons h _ => simp [graph_adj] at h

end TauCeti.Examples.ElectricalNetworkFoster
