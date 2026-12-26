/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
public import TauCeti.Combinatorics.ElectricalNetwork.BurtonPemantle
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.TransferCurrent

/-!
# The transfer-current theorem on small networks

Probabilities that the weighted uniform spanning tree contains given edges, computed from transfer
currents by the transfer-current theorem.

* Unit triangle: each edge has probability `2/3`, and two edges have probability
  `1/3 = (2/3)² - (-1/3)²`. The theorem needs distinct edges: for the edge `01` listed twice, with
  its two orientations, the determinant is `0` and not `2/3`.
* Unit `K₄`, with `16` spanning trees: two adjacent edges have probability `3/16`, two disjoint
  edges `1/4` and the star at a vertex `1/16`.
* Weighted triangle with `c(0, 1) = 1`, `c(1, 2) = 2` and `c(0, 2) = 3`: the edges `01` and `12`
  have probability `2/11`, the weight `2` of the tree `{01, 12}` over the total weight
  `3 + 2 + 6 = 11`, and the triangle has probability `0`.
* Triangle with a pendant edge: the bridge lies in every spanning tree.
* The empty network on two vertices: connectivity cannot be dropped, as for the empty family the
  probability is `0` and the determinant is `1`.
-/

public section

namespace TauCeti.Examples.ElectricalNetworkBurtonPemantle

open TauCeti ElectricalNetwork ElectricalNetworkCommuteTime ElectricalNetworkTransferCurrent

/-! ### The unit triangle -/

/-- An edge of the unit triangle lies in the uniform spanning tree with probability `2/3`. -/
theorem ust_unitTriangle_zero_one : unitTriangle.ust.real {T | s(0, 1) ∈ T} = 2 / 3 := by
  rw [unitTriangle.ust_real_mem (0, 1), transferCurrent_unitTriangle_zero_one_zero_one]

/-- Two edges of the unit triangle lie in the uniform spanning tree with probability `1/3`. -/
theorem ust_unitTriangle_zero_one_one_two :
    unitTriangle.ust.real {T | s(0, 1) ∈ T ∧ s(1, 2) ∈ T} = 1 / 3 := by
  rw [unitTriangle.ust_real_mem_and_mem (e := (0, 1)) (f := (1, 2)) (by decide),
    ust_real_mem, ust_real_mem, unitTriangle_eq_complete]
  norm_num [transferCurrent_complete]

/-- **Distinct edges are needed in the transfer-current theorem**: listing the edge `01` of the
unit triangle with both of its orientations gives a singular matrix, while the edge has
probability `2/3`. -/
theorem det_transferCurrent_unitTriangle_repeated :
    (Matrix.of fun i j => unitTriangle.transferCurrent
        ((![(0, 1), (1, 0)] : Fin 2 → Fin 3 × Fin 3) i)
        ((![(0, 1), (1, 0)] : Fin 2 → Fin 3 × Fin 3) j)).det = 0 := by
  norm_num [Matrix.det_fin_two, unitTriangle_eq_complete, transferCurrent_complete]

/-! ### The unit `K₄` -/

/-- Two adjacent edges of the unit `K₄` lie in the uniform spanning tree with probability `3/16`:
three of the sixteen spanning trees contain both. -/
theorem ust_complete_fin_four_adjacent :
    (⊤ : SimpleGraph (Fin 4)).unitNetwork.ust.real {T | s(0, 1) ∈ T ∧ s(0, 2) ∈ T} = 3 / 16 := by
  rw [ust_real_mem_and_mem _ (e := (0, 1)) (f := (0, 2)) (by decide), ust_real_mem, ust_real_mem]
  norm_num [transferCurrent_complete]

/-- Two disjoint edges of the unit `K₄` lie in the uniform spanning tree with probability `1/4`:
the two events are independent. -/
theorem ust_complete_fin_four_disjoint :
    (⊤ : SimpleGraph (Fin 4)).unitNetwork.ust.real {T | s(0, 1) ∈ T ∧ s(2, 3) ∈ T} = 1 / 4 := by
  rw [ust_real_mem_and_mem _ (e := (0, 1)) (f := (2, 3)) (by decide), ust_real_mem, ust_real_mem]
  norm_num [transferCurrent_complete]

/-- The uniform spanning tree of the unit `K₄` is the star at `0` with probability `1/16`. -/
theorem ust_complete_fin_four_star :
    (⊤ : SimpleGraph (Fin 4)).unitNetwork.ust.real 
        {T | s(0, 1) ∈ T ∧ s(0, 2) ∈ T ∧ s(0, 3) ∈ T} = 1 / 16 := by
  have h := (⊤ : SimpleGraph (Fin 4)).unitNetwork.ust_real_forall_mem_eq_det (by simp)
    (e := ![(0, 1), (0, 2), (0, 3)]) (by decide)
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true] at h
  refine h.trans ?_
  rw [Matrix.det_fin_three]
  norm_num [transferCurrent_complete]

/-! ### The weighted triangle and the triangle with a pendant edge -/

/-- On the weighted triangle the edges `01` and `12` lie in the weighted uniform spanning tree with
probability `2/11`. -/
theorem ust_weightedTriangle_zero_one_one_two :
    weightedTriangle.ust.real {T | s(0, 1) ∈ T ∧ s(1, 2) ∈ T} = 2 / 11 := by
  obtain ⟨h₁, h₂⟩ := transferCurrent_weightedTriangle_zero_one_one_two
  rw [ust_real_mem_and_mem _ (e := (0, 1)) (f := (1, 2)) (by decide), ust_real_mem, ust_real_mem,
    h₁, h₂]
  norm_num [transferCurrent_apply, voltage_weightedTriangle_zero_one,
    voltage_weightedTriangle_one_two, weightedTriangle_cond]

/-- The three edges of the weighted triangle form a cycle, and lie together in the weighted uniform
spanning tree with probability `0`. -/
theorem ust_weightedTriangle_cycle :
    weightedTriangle.ust.real {T | s(0, 1) ∈ T ∧ s(1, 2) ∈ T ∧ s(0, 2) ∈ T} = 0 := by
  have h := weightedTriangle.ust_real_forall_mem_eq_det ⟨weightedTriangle_preconnected⟩
    (e := ![(0, 1), (1, 2), (0, 2)]) (by decide)
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true] at h
  refine h.trans ?_
  rw [Matrix.det_fin_three]
  norm_num [transferCurrent_apply, voltage_weightedTriangle_zero_one,
    voltage_weightedTriangle_one_two, voltage_weightedTriangle_zero_two, weightedTriangle_cond]

/-- The bridge `23` of the triangle with a pendant edge lies in the uniform spanning tree with
probability `1`. -/
theorem ust_pendantTriangle_two_three :
    pendantTriangle.ust.real {T | s(2, 3) ∈ T} = 1 := by
  rw [pendantTriangle.ust_real_mem (2, 3), transferCurrent_pendantTriangle_two_three_two_three]

/-! ### Connectivity is needed -/

/-- **Connectivity is needed in the transfer-current theorem**: on two vertices without an edge,
for the empty family of pairs, the probability is `0` and the determinant is `1`. -/
theorem ust_bot_forall_mem_ne_det (e : Fin 0 → Fin 2 × Fin 2) :
    (⊥ : SimpleGraph (Fin 2)).unitNetwork.ust.real {T | ∀ i, s((e i).1, (e i).2) ∈ T} ≠
      (Matrix.of fun i j =>
        (⊥ : SimpleGraph (Fin 2)).unitNetwork.transferCurrent (e i) (e j)).det := by
  rw [ust_eq_zero_of_not_connected _ fun h => by simpa using h.preconnected 0 1]
  simp

end TauCeti.Examples.ElectricalNetworkBurtonPemantle
