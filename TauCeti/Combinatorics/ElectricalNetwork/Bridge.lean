/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.ElectricalNetwork.EffectiveResistance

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

For a bridge `xy`, the indicator of the vertices joined to `x` by a walk avoiding `xy` is harmonic
away from `x` and `y` and sends the current `c(x, y)` out of `x`, so
`TauCeti.ElectricalNetwork.effResistance_eq_div` gives `R(x ↔ y) = 1 / c(x, y)`. Conversely, if
`c(x, y) R(x ↔ y) = 1`, all of the unit current from `x` to `y` flows through the edge `xy`. Then
the voltage keeps its maximum `R(x ↔ y)` along every walk from `x` that avoids `xy`, by the
maximum principle, and no such walk reaches `y`, where the voltage is `0`.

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

omit [Fintype V] [DecidableEq V] in
/-- A potential that takes the same value at the two ends of every edge other than `xy` carries no
current through any pair of vertices other than `xy`. -/
private theorem cond_mul_sub_eq_zero_of_adj {f : V → ℝ}
    (hf : ∀ u w, (N.graph.deleteEdges {s(x, y)}).Adj u w → f u = f w) (u w : V)
    (huw : s(u, w) ≠ s(x, y)) : N.cond u w * (f w - f u) = 0 := by
  rcases (N.nonneg u w).eq_or_lt with hc | hc
  · rw [← hc, zero_mul]
  rcases eq_or_ne u w with rfl | hne
  · simp
  rw [hf u w ((SimpleGraph.deleteEdges_adj ..).2 ⟨N.graph_adj.2 ⟨hne, hc⟩, huw⟩), sub_self,
    mul_zero]

/-- **The effective resistance of a bridge**: on a preconnected network, if `xy` is a bridge, then
`R(x ↔ y) = 1 / c(x, y)`. -/
theorem effResistance_eq_inv_of_isBridge (hN : N.graph.Preconnected)
    (h : N.graph.IsBridge s(x, y)) : N.effResistance x y = (N.cond x y)⁻¹ := by
  classical
  have hxy : x ≠ y := by
    rintro rfl
    exact SimpleGraph.isBridge_iff.1 h .rfl
  set H := N.graph.deleteEdges {s(x, y)}
  set W : V → ℝ := fun u => if H.Reachable x u then 1 else 0
  have hWx : W x = 1 := by simp [W]
  have hWy : W y = 0 := by
    have hy : ¬H.Reachable x y := SimpleGraph.isBridge_iff.1 h
    simp [W, hy]
  have hne (u w : V) (hu : u ≠ x) (hu' : u ≠ y) : s(u, w) ≠ s(x, y) := by
    simp [hu, hu']
  -- `W` is constant along every edge other than `xy`.
  have hWadj (u w : V) (huw : H.Adj u w) : W u = W w := by
    have hiff : H.Reachable x u ↔ H.Reachable x w :=
      ⟨fun hr => hr.trans huw.reachable, fun hr => hr.trans huw.symm.reachable⟩
    simp only [W, hiff]
  -- Only the edge `xy` carries current: `W` is harmonic away from `x` and `y`, and the current
  -- it sends out of `x` is `c(x, y)`.
  have hW (u : V) (hu : u ∉ ({x, y} : Set V)) : N.HarmonicAt W u := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
    exact N.harmonicAt_def.2 <| sum_eq_zero fun w _ =>
      N.cond_mul_sub_eq_zero_of_adj hWadj u w (hne u w hu.1 hu.2)
  have hcur : ∑ w, N.cond x w * (W x - W w) = N.cond x y := by
    rw [sum_eq_single y, hWx, hWy, sub_zero, mul_one]
    · intro w _ hwy
      have hxw : s(x, w) ≠ s(x, y) := by simp [hwy, hxy]
      rw [← neg_sub, mul_neg, N.cond_mul_sub_eq_zero_of_adj hWadj x w hxw, neg_zero]
    · simp
  rw [N.effResistance_eq_div hN hW (by rw [hWx, hWy]; exact one_ne_zero), hcur, hWx, hWy,
    sub_zero, one_div]

/-- If `c(x, y) R(x ↔ y) = 1`, then on a preconnected network the voltage of the unit current from
`x` to `y` keeps its maximum `R(x ↔ y)` along every step from a maximizer that avoids the edge
`xy`. -/
private theorem voltage_eq_effResistance_of_adj (hN : N.graph.Preconnected) (hxy : x ≠ y)
    (h : N.cond x y * N.effResistance x y = 1) {u w : V}
    (huw : (N.graph.deleteEdges {s(x, y)}).Adj u w)
    (hu : N.voltage x y u = N.effResistance x y) :
    N.voltage x y w = N.effResistance x y := by
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at huw
  have hle (t : V) : N.voltage x y t ≤ N.effResistance x y := N.voltage_le_effResistance x y t
  rcases eq_or_ne u y with huy | huy
  · -- The voltage vanishes at `y`, below the positive resistance `R(x ↔ y)`.
    subst u
    exact absurd hu ((N.voltage_apply_right x y).trans_ne (N.effResistance_pos hN hxy).ne)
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
  · have hxy : x ≠ y := by
      rintro rfl
      simp at h
    rw [SimpleGraph.isBridge_iff]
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
        exact fun hu => ih (N.voltage_eq_effResistance_of_adj hN hxy h hadj hu)
    exact (N.effResistance_pos hN hxy).ne
      ((N.voltage_apply_right x y).symm.trans (key p (effResistance_def N x y).symm))
  · have hadj := (h.reachable_iff_adj).1 (hN x y)
    rw [N.effResistance_eq_inv_of_isBridge hN h, mul_inv_cancel₀ (N.cond_pos_of_adj hadj).ne']

/-- **Trees and effective resistance**: a preconnected network is acyclic, that is, a tree when it
has a vertex, exactly when every edge `xy` has the effective resistance `R(x ↔ y) = 1 / c(x, y)`
of the edge alone. -/
theorem isAcyclic_iff_forall_cond_mul_effResistance_eq_one (hN : N.graph.Preconnected) :
    N.graph.IsAcyclic ↔ ∀ ⦃x y : V⦄, N.graph.Adj x y → N.cond x y * N.effResistance x y = 1 := by
  simp only [SimpleGraph.isAcyclic_iff_forall_adj_isBridge, N.cond_mul_effResistance_eq_one_iff hN]

end TauCeti.ElectricalNetwork
