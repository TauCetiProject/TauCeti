/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.EffectiveResistance
public import TauCeti.Combinatorics.ResistorNetwork.EffectiveResistance

/-!
# Foster's theorem for electrical networks

**Foster's theorem** says that on a connected network on `n` vertices the edges carry, in total,
`n - 1` units of normalized resistance: `∑ₑ c(e) R(e) = n - 1`, the sum running over the edges
`e` with conductance `c(e)` and effective resistance `R(e)` between their ends. Written as a double
sum over ordered pairs of vertices, in which every edge appears twice and loops contribute nothing,
it reads `∑ x, ∑ y, c x y * R(x ↔ y) = 2 (n - 1)`.

The edge-indexed `TauCeti.ResistorNetwork` already carries Foster's theorem,
`TauCeti.ResistorNetwork.sum_effectiveResistance_div_resistance`, proved by computing a trace of
the Laplacian against a right inverse. This file deduces the version for networks given by
conductances from it. A network `N` defines a resistor network `N.toResistorNetwork` with one
resistor of resistance `2 / c x y` for every ordered pair `(x, y)` of positive conductance: each
edge becomes two parallel resistors, one in each orientation, of total conductance `c x y`, and a
loop becomes two loops, which carry no current. The two networks have the same Laplacian and the
same graph, so on a connected network they have the same effective resistances.

## Main definitions

* `TauCeti.ElectricalNetwork.toResistorNetwork`: the resistor network of an electrical network.

## Main results

* `TauCeti.ElectricalNetwork.laplacian_toResistorNetwork_apply`: the two Laplacians agree.
* `TauCeti.ElectricalNetwork.toSimpleGraph_toResistorNetwork`: the two graphs agree.
* `TauCeti.ElectricalNetwork.effectiveResistance_toResistorNetwork`: on a preconnected network
  the two effective resistances agree.
* `TauCeti.ElectricalNetwork.sum_cond_mul_effResistance`: **Foster's theorem**.

## References

* R. M. Foster, *The average impedance of an electrical network*, Contributions to Applied
  Mechanics (Reissner Anniversary Volume), 1949, 333–340.
* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Exercise 2.65 and its comment.
-/

public section

open Finset Matrix

namespace TauCeti.ElectricalNetwork

variable {V : Type*} (N : ElectricalNetwork V)

/-- The resistor network of an electrical network: every ordered pair `(x, y)` of vertices with
positive conductance carries a resistor from `x` to `y` of resistance `2 / c x y`. An edge thus
becomes two parallel resistors, one in each orientation, of total conductance `c x y`, and a loop
becomes two loops. -/
noncomputable def toResistorNetwork : ResistorNetwork V {p : V × V // 0 < N.cond p.1 p.2} where
  src e := e.val.1
  tgt e := e.val.2
  resistance e := 2 / N.cond e.val.1 e.val.2
  resistance_pos e := div_pos two_pos e.property

/-- The resistor of an ordered pair `(x, y)` starts at `x`. -/
@[simp]
theorem toResistorNetwork_src (e : {p : V × V // 0 < N.cond p.1 p.2}) :
    N.toResistorNetwork.src e = e.val.1 := (rfl)

/-- The resistor of an ordered pair `(x, y)` ends at `y`. -/
@[simp]
theorem toResistorNetwork_tgt (e : {p : V × V // 0 < N.cond p.1 p.2}) :
    N.toResistorNetwork.tgt e = e.val.2 := (rfl)

/-- The resistor of an ordered pair `(x, y)` has resistance `2 / c x y`. -/
@[simp]
theorem toResistorNetwork_resistance (e : {p : V × V // 0 < N.cond p.1 p.2}) :
    N.toResistorNetwork.resistance e = 2 / N.cond e.val.1 e.val.2 := (rfl)

/-- The resistor network of an electrical network has the graph of the network. -/
@[simp]
theorem toSimpleGraph_toResistorNetwork : N.toResistorNetwork.toSimpleGraph = N.graph := by
  ext x y
  simp [graph_adj, N.symm y x]

variable [Fintype V]

/-- A sum over the resistors of `N.toResistorNetwork` of a function weighted by the conductance
is the double sum over all ordered pairs of vertices: the pairs of conductance zero contribute
nothing. -/
private theorem sum_cond_mul_eq_sum_sum (g : V → V → ℝ) :
    ∑ e : {p : V × V // 0 < N.cond p.1 p.2}, N.cond e.val.1 e.val.2 * g e.val.1 e.val.2 =
      ∑ x, ∑ y, N.cond x y * g x y := by
  classical
  rw [← Finset.sum_subtype (univ.filter fun p : V × V => 0 < N.cond p.1 p.2) (by simp)
    (fun p => N.cond p.1 p.2 * g p.1 p.2), Finset.sum_filter, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with hp
  · rfl
  · simp [le_antisymm (not_lt.1 hp) (N.nonneg p.1 p.2)]

variable [DecidableEq V]

/-- The resistor network of an electrical network has the Laplacian of the network. -/
@[simp]
theorem laplacian_toResistorNetwork_apply (f : V → ℝ) :
    N.toResistorNetwork.laplacian f = N.laplacian *ᵥ f := by
  funext v
  -- Each resistor `(x, y)` sends the current `c x y * (f x - f y) / 2` out of `x` and into `y`.
  have he (e : {p : V × V // 0 < N.cond p.1 p.2}) :
      (((f (N.toResistorNetwork.src e) - f (N.toResistorNetwork.tgt e)) /
          N.toResistorNetwork.resistance e) •
        (Pi.single (N.toResistorNetwork.src e) 1 - Pi.single (N.toResistorNetwork.tgt e) 1 :
          V → ℝ)) v =
        N.cond e.val.1 e.val.2 * ((f e.val.1 - f e.val.2) / 2 *
          ((Pi.single e.val.1 1 : V → ℝ) v - (Pi.single e.val.2 1 : V → ℝ) v)) := by
    simp only [toResistorNetwork_src, toResistorNetwork_tgt, toResistorNetwork_resistance,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
  rw [ResistorNetwork.laplacian_apply, Finset.sum_apply, Finset.sum_congr rfl fun e _ => he e,
    N.sum_cond_mul_eq_sum_sum fun x y =>
      (f x - f y) / 2 * ((Pi.single x 1 : V → ℝ) v - (Pi.single y 1 : V → ℝ) v),
    laplacian_mulVec_apply]
  simp only [mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm (f := fun x y => if v = y then N.cond x y * ((f x - f y) / 2) else 0)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [N.symm y v]
  ring

/-- On a preconnected network, the effective resistance of the resistor network of an electrical
network is the effective resistance `R(a ↔ b)` of the network. -/
theorem effectiveResistance_toResistorNetwork (hN : N.graph.Preconnected) (a b : V) :
    N.toResistorNetwork.effectiveResistance a b = N.effResistance a b := by
  rw [N.toResistorNetwork.effectiveResistance_eq (f := N.voltage a b)
    (by rw [laplacian_toResistorNetwork_apply, N.laplacian_mulVec_voltage hN]),
    voltage_apply_right, sub_zero, effResistance_def]

/-- **Foster's theorem**: on a connected network on `n` vertices, `∑ x, ∑ y, c x y * R(x ↔ y)`
is `2 (n - 1)`. Every edge appears twice in the double sum and loops contribute `0`, so the sum
of `c(e) R(e)` over the edges `e` is `n - 1`. -/
theorem sum_cond_mul_effResistance (hN : N.graph.Connected) :
    ∑ x, ∑ y, N.cond x y * N.effResistance x y = 2 * (Fintype.card V - 1) := by
  have h := N.toResistorNetwork.sum_effectiveResistance_div_resistance
    (by rwa [toSimpleGraph_toResistorNetwork])
  simp only [N.effectiveResistance_toResistorNetwork hN.preconnected, toResistorNetwork_src,
    toResistorNetwork_tgt, toResistorNetwork_resistance] at h
  have hdiv (x y : V) : N.effResistance x y / (2 / N.cond x y) =
      N.cond x y * (N.effResistance x y / 2) := by
    rw [div_div_eq_mul_div]
    ring
  simp only [hdiv] at h
  rw [N.sum_cond_mul_eq_sum_sum fun x y => N.effResistance x y / 2] at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

end TauCeti.ElectricalNetwork
