/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Star
public import TauCeti.Combinatorics.ElectricalNetwork.EffectiveResistance
import TauCeti.Combinatorics.ElectricalNetwork.Tree
import TauCeti.Combinatorics.SimpleGraph.Star

/-!
# Weights and effective resistances of a star

The unit network of the star `SimpleGraph.starGraph r` on `n` vertices joins the centre `r` to each
of the other `n - 1` vertices, the leaves, by a unit resistor. The centre has weight `n - 1`, every
leaf has weight `1`, and the total weight is `2 (n - 1)`. The star is a tree, so the effective
resistance between two vertices is their distance in the star
(`SimpleGraph.IsTree.effResistance_unitNetwork`): every edge has resistance `1`, and two distinct
leaves are at resistance `2`.

For the lower bound `(c(x) + c(x, y))⁻¹ + (c(y) + c(x, y))⁻¹ ≤ R(x ↔ y)` on the resistance of
an edge (`TauCeti.ElectricalNetwork.inv_add_inv_le_effResistance`), stars are the extreme opposite
to complete graphs, where it is an equality: every edge of a star has the largest resistance `1`
that an edge of unit conductance can have, while the bound is `1 / 2 + 1 / n`.

## Main results

* `SimpleGraph.weight_unitNetwork_starGraph`: the centre has weight `n - 1` and every leaf weight
  `1`.
* `SimpleGraph.totalWeight_unitNetwork_starGraph`: the total weight is `2 (n - 1)`.
* `SimpleGraph.effResistance_unitNetwork_starGraph`: the resistance between two distinct vertices
  is `1` when one of them is the centre and `2` otherwise.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Exercise 2.132.
-/

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In the unit star on `n` vertices, the centre has weight `n - 1`, its number of neighbours, and
every other vertex has weight `1`. -/
@[simp high]
theorem weight_unitNetwork_starGraph {r : V} (x : V) :
    (starGraph r).unitNetwork.weight x = if x = r then (Fintype.card V : ℝ) - 1 else 1 := by
  have : Nonempty V := ⟨r⟩
  rw [weight_unitNetwork]
  split_ifs with h
  · rw [h, degree_starGraph_center, Nat.cast_pred Fintype.card_pos]
  · rw [degree_starGraph_of_ne_center h, Nat.cast_one]

/-- The unit star on `n` vertices has total weight `2 (n - 1)`, twice its number of edges. -/
@[simp high]
theorem totalWeight_unitNetwork_starGraph (r : V) :
    (starGraph r).unitNetwork.totalWeight = 2 * ((Fintype.card V : ℝ) - 1) := by
  have : Nonempty V := ⟨r⟩
  rw [(isTree_starGraph r).totalWeight_unitNetwork, Nat.cast_pred Fintype.card_pos]

/-- **Resistances in a star.** In the unit star centred at `r`, two distinct vertices are at
effective resistance `1` when one of them is the centre and at effective resistance `2` otherwise:
the resistance is the distance in the star. -/
@[simp]
theorem effResistance_unitNetwork_starGraph {r : V} (x y : V) :
    (starGraph r).unitNetwork.effResistance x y =
      if x = y then 0 else if x = r ∨ y = r then 1 else 2 := by
  rw [(isTree_starGraph r).effResistance_unitNetwork, dist_starGraph]
  split_ifs <;> norm_num

end SimpleGraph
