/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
public import TauCeti.Combinatorics.ElectricalNetwork.Energy
public import TauCeti.Combinatorics.ElectricalNetwork.NashWilliams
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.EffectiveResistance

/-!
# Voltages, unit currents, minimizing potentials and cutsets

The objects behind the variational principles, computed on small networks.

* On the unit triangle, the voltage of the unit current from `0` to `2` is `(2/3, 1/3, 0)`. The
  unit current sends `2/3` along the edge `02` and `1/3` through the vertex `1`, with energy
  `4/9 + 1/9 + 1/9 = 2/3 = R(0 ↔ 2)`, as Thomson's principle requires. The unit flow along the
  edge `02` alone has the larger energy `1`.
* The support condition of a unit flow is needed: on the unit path `0 — 1 — 2`, the antisymmetric
  function sending one unit directly from `0` to `2`, across a pair of zero conductance, satisfies
  Kirchhoff's node law and has energy `0`, below `R(0 ↔ 2) = 2`.
* Dirichlet's principle: on the unit triangle the potential `(1, 1/2, 0)` has Dirichlet energy
  `1/4 + 1/4 + 1 = 3/2 = 1 / R(0 ↔ 2)` and is the rescaled voltage. Connectivity is needed: on
  the unit edge `01` together with an isolated vertex `2`, every potential equal to `1` at `0` and
  `0` at `1` has energy `1`, while `1 / R(0 ↔ 1)` is the junk value `0`.
* The Nash-Williams inequality is sharp on the unit path, whose two single edges are disjoint
  cutsets with the bound `1 + 1 = 2 = R(0 ↔ 2)`, and on the unit 4-cycle with opposite terminals,
  whose pairs of edges at `0` and at `2` are disjoint cutsets with the bound
  `1/2 + 1/2 = 1 = R(0 ↔ 2)`. Its connectivity hypothesis is needed: on the unit edge `01`
  together with an isolated vertex `2`, no walk joins `2` to `0`, so `{01}` is a cutset between
  them, and it gives the bound `1`, while `R(2 ↔ 0) = 0`.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, Theorem 9.10, Exercise 9.9 and Proposition 9.16.
* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §2.4 and §2.5.
-/

public section

open Finset Function

namespace TauCeti.Examples.ElectricalNetworkFlow

open TauCeti ElectricalNetwork ElectricalNetworkCommuteTime ElectricalNetworkEffectiveResistance

/-! ### The unit current on the unit triangle -/

/-- The voltage of the unit current from `0` to `2` on the unit triangle is `(2/3, 1/3, 0)`. -/
theorem voltage_unitTriangle : unitTriangle.voltage 0 2 = ![2 / 3, 1 / 3, 0] := by
  funext x
  have h := unitTriangle.apply_eq_add_div_effResistance_mul_voltage (a := 0) (z := 2)
    unitTriangle_preconnected (W := ![1, 1 / 2, 0]) (fun x hx => by
      fin_cases x
      · simp at hx
      · norm_num [harmonicAt_def, Fin.sum_univ_three, unitTriangle_cond]
      · simp at hx) x
  rw [effResistance_unitTriangle] at h
  fin_cases x <;> simp at h ⊢ <;> linarith

/-- The unit current from `0` to `2` on the unit triangle: `2/3` flows along the edge `02`, and
`1/3` along the path through `1`. -/
theorem current_unitTriangle :
    unitTriangle.current 0 2 =
      ![![0, 1 / 3, 2 / 3], ![-1 / 3, 0, 1 / 3], ![-2 / 3, -1 / 3, 0]] := by
  funext x y
  rw [current_apply, voltage_unitTriangle]
  fin_cases x <;> fin_cases y <;> norm_num [unitTriangle_cond]

/-- **Thomson's principle on the unit triangle**: the unit current has energy
`(2/3)² + (1/3)² + (1/3)² = 2/3`, the effective resistance `R(0 ↔ 2)`. -/
theorem flowEnergy_current_unitTriangle :
    unitTriangle.flowEnergy (unitTriangle.current 0 2) = 2 / 3 := by
  rw [current_unitTriangle, flowEnergy_def]
  norm_num [Fin.sum_univ_three, unitTriangle_cond]

/-- The flow sending one unit directly from `0` to `2`. -/
def directFlow : Fin 3 → Fin 3 → ℝ :=
  ![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]]

/-- The values of the direct flow from `0` to `2`. -/
theorem directFlow_apply (x y : Fin 3) :
    directFlow x y = ![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]] x y :=
  (rfl)

/-- The direct flow is antisymmetric. -/
theorem directFlow_antisymm (x y : Fin 3) : directFlow x y = -directFlow y x := by
  fin_cases x <;> fin_cases y <;> norm_num [directFlow_apply]

/-- The direct flow satisfies Kirchhoff's node law at `1`. -/
theorem sum_directFlow_eq_zero : ∀ x ∉ ({0, 2} : Set (Fin 3)), ∑ y, directFlow x y = 0 := by
  intro x hx
  fin_cases x
  · simp at hx
  · simp [Fin.sum_univ_three, directFlow_apply]
  · simp at hx

/-- One unit of the direct flow leaves `0`. -/
theorem sum_directFlow_eq_one : ∑ y, directFlow 0 y = 1 := by
  simp [Fin.sum_univ_three, directFlow_apply]

/-- On the unit triangle the direct flow along the edge `02` is a unit flow from `0` to `2`. -/
theorem isUnitFlow_directFlow_unitTriangle : unitTriangle.IsUnitFlow 0 2 directFlow where
  antisymm := directFlow_antisymm
  support x y hc := by
    fin_cases x <;> fin_cases y <;> simp_all [unitTriangle_cond, directFlow_apply]
  node := sum_directFlow_eq_zero
  strength := sum_directFlow_eq_one

/-- On the unit triangle the direct flow along the edge `02` has energy `1`. -/
theorem flowEnergy_directFlow_unitTriangle : unitTriangle.flowEnergy directFlow = 1 := by
  rw [flowEnergy_def]
  norm_num [Fin.sum_univ_three, unitTriangle_cond, directFlow_apply]

/-- **A unit flow that is not the unit current**: on the unit triangle the direct flow along the
edge `02` has energy `1`, more than the energy `R(0 ↔ 2) = 2/3` of the unit current. -/
theorem effResistance_lt_flowEnergy_directFlow_unitTriangle :
    unitTriangle.effResistance 0 2 < unitTriangle.flowEnergy directFlow := by
  rw [flowEnergy_directFlow_unitTriangle, effResistance_unitTriangle]
  norm_num

/-- On the unit path the direct flow from `0` to `2` crosses only the pair `02` of zero
conductance, so its energy is `0`. -/
theorem flowEnergy_directFlow_unitPath : unitPath.flowEnergy directFlow = 0 := by
  rw [flowEnergy_def]
  norm_num [Fin.sum_univ_three, unitPath_cond, directFlow_apply]

/-- **The support condition of a unit flow is needed**: on the unit path the direct flow from `0`
to `2` is antisymmetric, satisfies Kirchhoff's node law and sends one unit out of `0`, but its
energy `0` is below `R(0 ↔ 2) = 2`, so it is not a unit flow. -/
theorem not_isUnitFlow_directFlow_unitPath : ¬unitPath.IsUnitFlow 0 2 directFlow := by
  intro hθ
  have := unitPath.effResistance_le_flowEnergy hθ
  rw [flowEnergy_directFlow_unitPath, effResistance_unitPath] at this
  norm_num at this

/-! ### Dirichlet's principle -/

/-- **Dirichlet's principle on the unit triangle**: the potential `(1, 1/2, 0)` has energy
`1/4 + 1/4 + 1 = 3/2`, the effective conductance `1 / R(0 ↔ 2)`. -/
theorem dirichletEnergy_unitTriangle :
    unitTriangle.dirichletEnergy ![1, 1 / 2, 0] = (unitTriangle.effResistance 0 2)⁻¹ := by
  rw [effResistance_unitTriangle, dirichletEnergy_def]
  norm_num [Fin.sum_univ_three, unitTriangle_cond]

/-- The minimizing potential `(1, 1/2, 0)` on the unit triangle is the voltage rescaled to
`1` at `0`. -/
theorem eq_inv_effResistance_smul_voltage_unitTriangle :
    (![1, 1 / 2, 0] : Fin 3 → ℝ) =
      (unitTriangle.effResistance 0 2)⁻¹ • unitTriangle.voltage 0 2 :=
  (unitTriangle.dirichletEnergy_eq_inv_effResistance_iff unitTriangle_preconnected (by decide)
    (by simp) (by simp)).1 dirichletEnergy_unitTriangle

/-- The unit edge `0 — 1` together with an isolated vertex `2`. -/
noncomputable def unitEdgeAndPoint : ElectricalNetwork (Fin 3) where
  cond i j := ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]] i j
  symm i j := by fin_cases i <;> fin_cases j <;> rfl
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The conductances of the unit edge with an isolated vertex. -/
theorem unitEdgeAndPoint_cond (i j : Fin 3) :
    unitEdgeAndPoint.cond i j = ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]] i j :=
  (rfl)

/-- The isolated vertex makes the unit edge with an isolated vertex disconnected, so all its
effective resistances are the junk value `0`. -/
theorem effResistance_unitEdgeAndPoint (a z : Fin 3) : unitEdgeAndPoint.effResistance a z = 0 := by
  refine unitEdgeAndPoint.effResistance_eq_zero_of_not_connected (fun h => ?_) a z
  simpa [weight_def, Fin.sum_univ_three, unitEdgeAndPoint_cond] using
    weight_pos_of_preconnected unitEdgeAndPoint h.preconnected 2

/-- **Dirichlet's principle needs connectivity**: on the unit edge `01` with an isolated vertex,
the least energy of a potential equal to `1` at `0` and `0` at `1` is `1`, while
`1 / R(0 ↔ 1)` is the junk value `0` (`effResistance_unitEdgeAndPoint`). -/
theorem isLeast_dirichletEnergy_unitEdgeAndPoint :
    IsLeast (unitEdgeAndPoint.dirichletEnergy '' {f | f 0 = 1 ∧ f 1 = 0}) 1 := by
  have h (f : Fin 3 → ℝ) (hf : f 0 = 1 ∧ f 1 = 0) : unitEdgeAndPoint.dirichletEnergy f = 1 := by
    rw [dirichletEnergy_def]
    norm_num [Fin.sum_univ_three, unitEdgeAndPoint_cond, hf.1, hf.2]
  refine ⟨⟨![1, 0, 0], ⟨by simp, by simp⟩, h _ ⟨by simp, by simp⟩⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact (h f hf).ge

/-! ### Cutsets and the Nash-Williams inequality -/

/-- A walk from `a` to `z ≠ a` crosses every set of pairs that contains each edge of positive
conductance at `a`. -/
private theorem exists_mem_edges_of_cond_pos_start {V : Type*}
    {N : ElectricalNetwork V} {a z : V} (h : a ≠ z) {S : Finset (Sym2 V)}
    (hS : ∀ y, 0 < N.cond a y → s(a, y) ∈ S) (p : N.graph.Walk a z) : ∃ e ∈ p.edges, e ∈ S :=
  have hp := p.not_nil_of_ne h
  ⟨_, p.mk_start_snd_mem_edges hp, hS _ (N.cond_pos_of_adj (p.adj_snd hp))⟩

/-- A walk from `a` to `z ≠ a` crosses every set of pairs that contains each edge of positive
conductance at `z`. -/
private theorem exists_mem_edges_of_cond_pos_end {V : Type*}
    {N : ElectricalNetwork V} {a z : V} (h : a ≠ z) {S : Finset (Sym2 V)}
    (hS : ∀ y, 0 < N.cond y z → s(y, z) ∈ S) (p : N.graph.Walk a z) : ∃ e ∈ p.edges, e ∈ S :=
  have hp := p.not_nil_of_ne h
  ⟨_, p.mk_penultimate_end_mem_edges hp, hS _ (N.cond_pos_of_adj (p.adj_penultimate hp))⟩

/-- The two single edges of the unit path. -/
def unitPathCuts : Fin 2 → Finset (Sym2 (Fin 3)) :=
  ![{s(0, 1)}, {s(1, 2)}]

/-- The two single edges of the unit path are disjoint. -/
theorem pairwise_disjoint_unitPathCuts : Pairwise (Disjoint on unitPathCuts) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [onFun, unitPathCuts]

/-- Each single edge of the unit path separates its ends. -/
theorem exists_mem_edges_mem_unitPathCuts (k : Fin 2) (p : unitPath.graph.Walk 0 2) :
    ∃ e ∈ p.edges, e ∈ unitPathCuts k := by
  fin_cases k
  · exact exists_mem_edges_of_cond_pos_start (by decide) (fun y hy => by
      fin_cases y <;> simp_all [unitPathCuts, unitPath_cond]) p
  · exact exists_mem_edges_of_cond_pos_end (by decide) (fun y hy => by
      fin_cases y <;> simp_all [unitPathCuts, unitPath_cond]) p

/-- **The Nash-Williams inequality is sharp on the unit path**: its two single edges give the
bound `1 + 1 = 2 = R(0 ↔ 2)`. -/
theorem sum_inv_unitPathCuts :
    ∑ k, (∑ e ∈ unitPathCuts k, unitPath.edgeCond e)⁻¹ = unitPath.effResistance 0 2 := by
  rw [effResistance_unitPath]
  norm_num [Fin.sum_univ_two, unitPathCuts, edgeCond_mk, unitPath_cond]

/-- The pairs of edges of the unit 4-cycle at `0` and at `2`. -/
def unitSquareCuts : Fin 2 → Finset (Sym2 (Fin 4)) :=
  ![{s(0, 1), s(0, 3)}, {s(1, 2), s(2, 3)}]

/-- The pairs of edges of the unit 4-cycle at `0` and at `2` are disjoint. -/
theorem pairwise_disjoint_unitSquareCuts : Pairwise (Disjoint on unitSquareCuts) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [onFun, unitSquareCuts]

/-- The pairs of edges of the unit 4-cycle at `0` and at `2` separate `0` from `2`. -/
theorem exists_mem_edges_mem_unitSquareCuts (k : Fin 2) (p : unitSquare.graph.Walk 0 2) :
    ∃ e ∈ p.edges, e ∈ unitSquareCuts k := by
  fin_cases k
  · exact exists_mem_edges_of_cond_pos_start (by decide) (fun y hy => by
      fin_cases y <;> simp_all [unitSquareCuts, unitSquare_cond]) p
  · exact exists_mem_edges_of_cond_pos_end (by decide) (fun y hy => by
      fin_cases y <;> simp_all [unitSquareCuts, unitSquare_cond, Sym2.eq_swap]) p

/-- **The Nash-Williams inequality is sharp on the unit 4-cycle**: between opposite vertices the
pairs of edges at the two terminals give the bound `1/2 + 1/2 = 1 = R(0 ↔ 2)`. -/
theorem sum_inv_unitSquareCuts :
    ∑ k, (∑ e ∈ unitSquareCuts k, unitSquare.edgeCond e)⁻¹ = unitSquare.effResistance 0 2 := by
  rw [effResistance_unitSquare_zero_two]
  norm_num [Fin.sum_univ_two, unitSquareCuts, edgeCond_mk, unitSquare_cond]

/-- On the unit edge `01` with an isolated vertex `2`, no walk joins `2` to `0`, so the single
edge `01` is a cutset between them. -/
theorem exists_mem_edges_unitEdgeAndPoint (p : unitEdgeAndPoint.graph.Walk 2 0) :
    ∃ e ∈ p.edges, e ∈ ({s(0, 1)} : Finset (Sym2 (Fin 3))) :=
  exists_mem_edges_of_cond_pos_start (by decide) (fun y hy => by
    fin_cases y <;> simp_all [unitEdgeAndPoint_cond]) p

/-- **The Nash-Williams inequality needs connectivity**: on the unit edge `01` with an isolated
vertex `2`, the cutset `{01}` between `2` and `0` gives the bound `1`, while `R(2 ↔ 0) = 0`. -/
theorem effResistance_lt_inv_edgeCond_unitEdgeAndPoint :
    unitEdgeAndPoint.effResistance 2 0 <
      (∑ e ∈ ({s(0, 1)} : Finset (Sym2 (Fin 3))), unitEdgeAndPoint.edgeCond e)⁻¹ := by
  rw [effResistance_unitEdgeAndPoint]
  norm_num [edgeCond_mk, unitEdgeAndPoint_cond]

end TauCeti.Examples.ElectricalNetworkFlow
