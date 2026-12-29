/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.EffectiveResistance

/-!
# Effective resistance on complete graphs

On the complete graph on `n` vertices with unit conductances, two distinct vertices `x` and `y`
have effective resistance `R(x ↔ y) = 2 / n`
(`SimpleGraph.effResistance_unitNetwork_top`). The potential equal to `1` at `x`, `0` at `y` and
`1 / 2` elsewhere is harmonic away from `x` and `y`: at any other vertex the currents towards `x`
and towards `y` cancel. It sends the current `1 + (n - 2) / 2 = n / 2` out of `x`, so
`TauCeti.ElectricalNetwork.effResistance_eq_div` gives `R(x ↔ y) = 1 / (n / 2)`.

Every vertex has weight `n - 1` (`SimpleGraph.weight_unitNetwork_top`), so the total weight is
`n (n - 1)` (`SimpleGraph.totalWeight_unitNetwork_top`).

For `n = 3` this is the resistance `2/3` between two corners of a triangle with unit sides, two
resistors `1` and `1 + 1` in parallel.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On `n` vertices, every vertex of the complete graph with unit conductances has weight
`n - 1`. -/
@[simp high]
theorem weight_unitNetwork_top (x : V) :
    (⊤ : SimpleGraph V).unitNetwork.weight x = Fintype.card V - 1 := by
  have : Nonempty V := ⟨x⟩
  rw [weight_unitNetwork, complete_graph_degree, Nat.cast_pred Fintype.card_pos]

/-- On `n` vertices, the complete graph with unit conductances has total weight `n (n - 1)`. -/
@[simp high]
theorem totalWeight_unitNetwork_top :
    (⊤ : SimpleGraph V).unitNetwork.totalWeight = Fintype.card V * (Fintype.card V - 1) := by
  rw [TauCeti.ElectricalNetwork.totalWeight_def, sum_congr rfl fun x _ => weight_unitNetwork_top x]
  simp [mul_sub]

/-- On the complete graph on `n` vertices with unit conductances, two distinct vertices have
effective resistance `2 / n`. -/
theorem effResistance_unitNetwork_top {x y : V} (hxy : x ≠ y) :
    (⊤ : SimpleGraph V).unitNetwork.effResistance x y = 2 / Fintype.card V := by
  set N := (⊤ : SimpleGraph V).unitNetwork
  set W : V → ℝ := fun u => if u = x then 1 else if u = y then 0 else 1 / 2
  -- At a vertex `u` other than `x` and `y`, the currents to `x` and to `y` cancel.
  have hW (u : V) (hu : u ∉ ({x, y} : Set V)) : N.HarmonicAt W u := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
    have h (w : V) : N.cond u w * (W w - W u) =
        (1 / 2 * if w = x then 1 else 0) - 1 / 2 * if w = y then 1 else 0 := by
      by_cases hwx : w = x
      · simp [N, W, hwx, hxy, hu.1, hu.2]
        norm_num
      · by_cases hwy : w = y
        · simp [N, W, hwy, hxy.symm, hu.1, hu.2]
        · by_cases hwu : u = w
          · simp [hwu, hwx, hwy]
          · simp [N, W, hwx, hwy, hwu, hu.1, hu.2]
    simp [TauCeti.ElectricalNetwork.harmonicAt_def, h, sum_sub_distrib]
  -- The current out of `x` is `1` towards `y` and `1 / 2` towards each of the other vertices.
  have hcur (w : V) : N.cond x w * (W x - W w) =
      (1 / 2 * (1 - if w = x then 1 else 0)) + 1 / 2 * if w = y then 1 else 0 := by
    by_cases hwx : w = x
    · simp [N, W, hwx, hxy]
    · by_cases hwy : w = y
      · simp [N, W, hwy, hxy, hxy.symm]
        norm_num
      · simp [N, W, hwx, hwy, Ne.symm hwx]
        norm_num
  rw [N.effResistance_eq_div (by simp [N]) hW (by simp [W, hxy.symm])]
  simp only [hcur, sum_add_distrib, ← mul_sum, sum_sub_distrib]
  simp [W, hxy.symm]
  ring

end SimpleGraph
