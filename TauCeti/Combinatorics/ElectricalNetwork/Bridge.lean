/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.ElectricalNetwork.NashWilliams

/-!
# The effective resistance of a bridge

On a network with conductances `c`, every pair of vertices satisfies `c(x, y) R(x ↔ y) ≤ 1`
(`TauCeti.ElectricalNetwork.cond_mul_effResistance_le_one`): when a unit current flows from `x`
to `y`, the current `c(x, y) R(x ↔ y)` through the edge `xy` is part of the unit current leaving
`x`. This file characterizes equality. On a preconnected network, `c(x, y) R(x ↔ y) = 1` exactly
when `xy` is a bridge of the graph of the network, that is, when every walk from `x` to `y` uses
the edge `xy`. The resistance of a bridge is then the resistance `1 / c(x, y)` of the edge alone:
no other path carries current in parallel with it.

So a preconnected network is acyclic, that is, a tree when it has a vertex, exactly when every
edge `e` has `R(e) = 1 / c(e)`. Then the terms `c(e) R(e)` of Foster's theorem
(`TauCeti.ElectricalNetwork.sum_cond_mul_effResistance`) are all `1`, and Foster's theorem counts
the `n - 1` edges of the tree.

## Main results

* `TauCeti.ElectricalNetwork.cond_mul_effResistance_eq_one_iff`: on a preconnected network,
  `c(x, y) R(x ↔ y) = 1` if and only if `xy` is a bridge.
* `TauCeti.ElectricalNetwork.effResistance_eq_inv_of_isBridge`: the effective resistance across a
  bridge `xy` is `1 / c(x, y)`.
* `TauCeti.ElectricalNetwork.isAcyclic_iff_forall_cond_mul_effResistance_eq_one`: a preconnected
  network is acyclic exactly when `c(x, y) R(x ↔ y) = 1` for every edge `xy`.

## Implementation notes

A bridge `xy` is a one-edge cutset between `x` and `y`, so the Nash-Williams inequality
`TauCeti.ElectricalNetwork.sum_inv_le_effResistance` gives `1 / c(x, y) ≤ R(x ↔ y)`, and
`TauCeti.ElectricalNetwork.cond_mul_effResistance_le_one` gives the reverse inequality.
Conversely, if `c(x, y) R(x ↔ y) = 1`, all of the unit current from `x` to `y` flows through the
edge `xy`. Then the voltage keeps its maximum `R(x ↔ y)` along every walk from `x` that avoids
`xy`, by the maximum principle, and no such walk reaches `y`, where the voltage is `0`.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Exercise 2.65 (Foster's theorem) and its comments, p. 599.
* R. M. Foster, The average impedance of an electrical network, in *Contributions to Applied
  Mechanics (Reissner Anniversary Volume)*, Edwards Brothers, Ann Arbor, 1949, 333–340.
-/

public section

open Finset

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [DecidableEq V] (N : ElectricalNetwork V) {x y : V}

/-- **The effective resistance of a bridge**: on a preconnected network, if `xy` is a bridge, then
`R(x ↔ y) = 1 / c(x, y)`. -/
theorem effResistance_eq_inv_of_isBridge (hN : N.graph.Preconnected)
    (h : N.graph.IsBridge s(x, y)) : N.effResistance x y = (N.cond x y)⁻¹ := by
  have hc : 0 < N.cond x y := N.cond_pos_of_adj (h.reachable_iff_adj.1 (hN x y))
  refine le_antisymm ?_ ?_
  · rw [← one_div, le_div_iff₀' hc]
    exact N.cond_mul_effResistance_le_one x y
  · -- The bridge `xy` is a one-edge cutset separating `x` from `y`.
    simpa using N.sum_inv_le_effResistance hN (fun _ : Unit => {s(x, y)})
      (fun i j hij => (hij (Subsingleton.elim i j)).elim)
      fun _ p => ⟨_, SimpleGraph.isBridge_iff_forall_walk_mem_edges.1 h p, mem_singleton_self _⟩

/-- If `c(x, y) R(x ↔ y) = 1`, then the voltage of the unit current from `x` to `y` keeps its
maximum `R(x ↔ y)` along every step from a maximizer that avoids the edge `xy`. -/
private theorem voltage_eq_effResistance_of_adj (h : N.cond x y * N.effResistance x y = 1)
    {u w : V} (huw : (N.graph.deleteEdges {s(x, y)}).Adj u w)
    (hu : N.voltage x y u = N.effResistance x y) :
    N.voltage x y w = N.effResistance x y := by
  -- `R(x ↔ y)` vanishes when `x = y` and on disconnected networks, so neither case occurs.
  have hR : N.effResistance x y ≠ 0 := right_ne_zero_of_mul_eq_one h
  have hxy : x ≠ y := by
    rintro rfl
    exact hR (N.effResistance_self x)
  have hN : N.graph.Preconnected := by
    by_contra hN
    exact hR (N.effResistance_eq_zero_of_not_connected (fun hc => hN hc.preconnected) x y)
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at huw
  have hle (t : V) : N.voltage x y t ≤ N.effResistance x y := N.voltage_le_effResistance x y t
  rcases eq_or_ne u y with huy | huy
  · -- The voltage vanishes at `y`, below the positive resistance `R(x ↔ y)`.
    subst u
    exact absurd hu ((N.voltage_apply_right x y).trans_ne hR.symm)
  rcases eq_or_ne u x with hux | hux
  · -- The edge `xy` alone carries the unit current, so no current flows from `x` to `w ≠ y`.
    subst u
    have hwy : w ≠ y := by
      rintro rfl
      exact huw.2 rfl
    have hsum := N.sum_cond_mul_voltage_sub_eq_one hN hxy
    rw [← add_sum_erase _ _ (mem_univ y), voltage_apply_right, sub_zero, ← effResistance_def, h,
      add_eq_left] at hsum
    have hterm := (sum_eq_zero_iff_of_nonneg fun t _ => mul_nonneg (N.nonneg x t)
      (sub_nonneg.2 (hle t))).1 hsum w (mem_erase.2 ⟨hwy, mem_univ w⟩)
    rw [mul_eq_zero] at hterm
    exact (sub_eq_zero.1 (hterm.resolve_left (N.cond_pos_of_adj huw.1).ne')).symm
  · -- At a vertex other than `x` and `y`, harmonicity propagates the maximum to the neighbours.
    rw [← hu]
    exact (N.harmonicAt_voltage (by simp [hux, huy])).eq_of_forall_le_of_adj
      (fun t _ => hu ▸ hle t) huw.1

/-- **Bridges and effective resistance**: on a preconnected network, `c(x, y) R(x ↔ y) = 1`
exactly when `xy` is a bridge of the graph of the network. Otherwise `c(x, y) R(x ↔ y) < 1`, by
`TauCeti.ElectricalNetwork.cond_mul_effResistance_le_one`. -/
theorem cond_mul_effResistance_eq_one_iff (hN : N.graph.Preconnected) (x y : V) :
    N.cond x y * N.effResistance x y = 1 ↔ N.graph.IsBridge s(x, y) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [SimpleGraph.isBridge_iff]
    intro hreach
    -- Along a walk from `x` to `y` avoiding `xy`, the voltage keeps its value `R(x ↔ y)` at `x`,
    -- but it vanishes at `y`.
    obtain ⟨p⟩ := hreach
    have key : ∀ {u w : V} (_ : (N.graph.deleteEdges {s(x, y)}).Walk u w),
        N.voltage x y u = N.effResistance x y → N.voltage x y w = N.effResistance x y := by
      intro u w q
      induction q with
      | nil => exact id
      | cons hadj _ ih =>
        exact fun hu => ih (N.voltage_eq_effResistance_of_adj h hadj hu)
    exact right_ne_zero_of_mul_eq_one h
      ((key p (effResistance_def N x y).symm).symm.trans (N.voltage_apply_right x y))
  · have hadj := (h.reachable_iff_adj).1 (hN x y)
    rw [N.effResistance_eq_inv_of_isBridge hN h, mul_inv_cancel₀ (N.cond_pos_of_adj hadj).ne']

/-- **Trees and effective resistance**: a preconnected network is acyclic, that is, a tree when it
has a vertex, exactly when every edge `xy` has the effective resistance `R(x ↔ y) = 1 / c(x, y)`
of the edge alone. -/
theorem isAcyclic_iff_forall_cond_mul_effResistance_eq_one (hN : N.graph.Preconnected) :
    N.graph.IsAcyclic ↔ ∀ ⦃x y : V⦄, N.graph.Adj x y → N.cond x y * N.effResistance x y = 1 := by
  simp only [SimpleGraph.isAcyclic_iff_forall_adj_isBridge, N.cond_mul_effResistance_eq_one_iff hN]

end TauCeti.ElectricalNetwork
