/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.HittingTime
public import TauCeti.Combinatorics.ElectricalNetwork.Star

/-!
# Tetali's formula and the resistance of an edge on stars

The unit star `SimpleGraph.starGraph r` on `n` vertices joins the centre `r` to each of the other
`n - 1` vertices, the leaves. The centre has weight `n - 1`, every leaf has weight `1`, every edge
has effective resistance `1`, and two distinct leaves are at resistance `2`
(`SimpleGraph.effResistance_unitNetwork_starGraph`). This file checks two results through
resistance on stars.

* *Tetali's formula*, `E_a τ_z = ½ ∑_x c(x) (R(a ↔ z) + R(z ↔ x) - R(x ↔ a))`
  (`TauCeti.ElectricalNetwork.meanHittingTime_walk_eq_sum_effResistance`), computes the mean
  hitting times of the star from its resistances alone.
  - From the centre to a leaf `x`, the term of the centre is `(n - 1) (1 + 1 - 0)`, that of `x` is
    `0` and that of each of the other `n - 2` leaves is `1 + 2 - 1 = 2`, so `E_r τ_x = 2 n - 3`.
    This is the mean time to pick the leaf `x` among `n - 1` equally likely ones, each failed
    attempt costing a return trip of two steps.
  - Between two distinct leaves `x` and `y`, the term of the centre is again `(n - 1) (2 + 1 - 1)`,
    that of `x` is `2 + 2 - 0 = 4`, that of `y` is `0` and that of each of the other `n - 3` leaves
    is `2`, so `E_x τ_y = 2 n - 2`. This is `1 + E_r τ_y`: the walk from `x` first steps to the
    centre.

  Both agree with the commute time identity: the walk from a leaf reaches the centre in one step,
  and `1 + (2 n - 3) = c_G R(x ↔ r) = 2 (n - 1) · 1`, while
  `E_x τ_y + E_y τ_x = 2 (2 n - 2) = c_G R(x ↔ y) = 2 (n - 1) · 2`.
* *The lower bound for the resistance of an edge*,
  `(c(x) + c(x, y))⁻¹ + (c(y) + c(x, y))⁻¹ ≤ R(x ↔ y)`
  (`TauCeti.ElectricalNetwork.inv_add_inv_le_effResistance`), is `1 / n + 1 / 2 ≤ 1` on every edge
  of the star: with `k = n - 1` leaves it is `1 / 2 + 1 / (k + 1)`. It is an equality for `n = 2`,
  a single unit edge, and strict as soon as the star has two leaves.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Exercises 2.108 and 2.132.
* P. Tetali, Random walks and the effective resistance of networks, *Journal of Theoretical
  Probability* 4 (1991), 101–109.
-/

public section

open Finset MeasureTheory SimpleGraph

namespace TauCeti.Examples.ElectricalNetworkStar

open TauCeti ElectricalNetwork

variable {V : Type*} [Fintype V] [DecidableEq V] {r : V}

/-! ### Tetali's formula on the star -/

section Tetali

variable [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **Tetali's formula from the centre to a leaf**: on the unit star with `n` vertices, the walk
from the centre `r` hits a given leaf `x` in mean time `E_r τ_x = 2 n - 3`. -/
theorem meanHittingTime_unitNetwork_starGraph_from_center {x : V} (hx : x ≠ r) :
    (starGraph r).unitNetwork.walk.meanHittingTime (Measure.dirac r) {x} =
      ENNReal.ofReal (2 * Fintype.card V - 3) := by
  rw [meanHittingTime_walk_eq_sum_effResistance _
    (by simpa using (connected_starGraph r).preconnected)]
  congr 1
  -- The centre contributes `2 (n - 1)`, the leaf `x` nothing, and every other leaf `2`.
  have hterm (w : V) : (starGraph r).unitNetwork.weight w *
      ((starGraph r).unitNetwork.effResistance r x + (starGraph r).unitNetwork.effResistance x w -
        (starGraph r).unitNetwork.effResistance w r) =
        2 + (if w = r then 2 * ((Fintype.card V : ℝ) - 2) else 0) - if w = x then 2 else 0 := by
    simp only [weight_unitNetwork_starGraph, effResistance_unitNetwork_starGraph]
    grind
  simp_rw [hterm, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const,
    card_univ, nsmul_eq_mul]
  ring

/-- **Tetali's formula between two leaves**: on the unit star with `n` vertices, the walk from a
leaf `x` hits another leaf `y` in mean time `E_x τ_y = 2 n - 2`. -/
theorem meanHittingTime_unitNetwork_starGraph_of_ne_center {x y : V} (hx : x ≠ r) (hy : y ≠ r)
    (hxy : x ≠ y) :
    (starGraph r).unitNetwork.walk.meanHittingTime (Measure.dirac x) {y} =
      ENNReal.ofReal (2 * (Fintype.card V - 1)) := by
  rw [meanHittingTime_walk_eq_sum_effResistance _
    (by simpa using (connected_starGraph r).preconnected)]
  congr 1
  -- The centre contributes `2 (n - 1)`, the leaf `x` `4`, the leaf `y` nothing, and every other
  -- leaf `2`.
  have hterm (w : V) : (starGraph r).unitNetwork.weight w *
      ((starGraph r).unitNetwork.effResistance x y + (starGraph r).unitNetwork.effResistance y w -
        (starGraph r).unitNetwork.effResistance w x) =
        2 + (if w = r then 2 * ((Fintype.card V : ℝ) - 2) else 0) + (if w = x then 2 else 0) -
          if w = y then 2 else 0 := by
    simp only [weight_unitNetwork_starGraph, effResistance_unitNetwork_starGraph]
    grind
  simp_rw [hterm, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const,
    card_univ, nsmul_eq_mul]
  ring

end Tetali

/-! ### The lower bound for the resistance of an edge -/

/-- **The lower bound for the resistance of an edge of a star.** On an edge `r x` of the unit star
with `n` vertices, `(c(r) + c(r, x))⁻¹ + (c(x) + c(r, x))⁻¹ = 1 / n + 1 / 2`: with `k = n - 1`
leaves this is `1 / 2 + 1 / (k + 1)`. -/
theorem inv_add_inv_unitNetwork_starGraph {x : V} (hx : x ≠ r) :
    ((starGraph r).unitNetwork.weight r + (starGraph r).unitNetwork.cond r x)⁻¹ +
        ((starGraph r).unitNetwork.weight x + (starGraph r).unitNetwork.cond r x)⁻¹ =
      (Fintype.card V : ℝ)⁻¹ + 2⁻¹ := by
  simp [hx, Ne.symm hx]
  norm_num

/-- **The lower bound for the resistance of an edge is strict on stars with two leaves.** On an
edge `r x` of the unit star with `n ≥ 3` vertices, the bound
`(c(r) + c(r, x))⁻¹ + (c(x) + c(r, x))⁻¹ = 1 / n + 1 / 2` is strictly below `R(r ↔ x) = 1`. For
`n = 2`, a single unit edge, both sides are `1`. -/
theorem inv_add_inv_lt_effResistance_unitNetwork_starGraph {x : V} (hx : x ≠ r)
    (hn : 3 ≤ Fintype.card V) :
    ((starGraph r).unitNetwork.weight r + (starGraph r).unitNetwork.cond r x)⁻¹ +
        ((starGraph r).unitNetwork.weight x + (starGraph r).unitNetwork.cond r x)⁻¹ <
      (starGraph r).unitNetwork.effResistance r x := by
  rw [inv_add_inv_unitNetwork_starGraph hx, effResistance_unitNetwork_starGraph]
  have hn' : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have : (Fintype.card V : ℝ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) hn'
  simp only [Ne.symm hx, ite_false, true_or, ite_true]
  linarith

end TauCeti.Examples.ElectricalNetworkStar
