/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Order.Dilworth.Matching
import TauCeti.Combinatorics.Enumerative.ExponentialFormula.SetPartitions
import TauCeti.Order.Partition.Arcs

/-!
# Order matchings of a chain are counted by Stirling numbers

An order matching of a finite set `s` of points of a linear order, for the relation `<`, is a set of
increasing pairs of points of `s` in which every point is the left end of at most one pair and the
right end of at most one pair (`Finset.IsOrderMatching`). These matchings are the arc diagrams of
the partitions of `s` (`Finpartition.bijOn_ofPairs`), a matching with `k` pairs being the diagram
of a partition into `#s - k` parts. So their number is a Stirling number of the second kind.

## Main results

* `Finset.natCard_isOrderMatching_lt_card_eq`: a finite set `s` of points of a linear order has
  `S(#s, #s - k)` order matchings with `k` pairs.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  Corollary 2.4.2, pp. 235–236.
-/

public section

open Finset

/-- **Order matchings of a chain are counted by Stirling numbers.** A finite set `s` of points of a
linear order has `S(#s, #s - k)` order matchings for `<` with `k` pairs, for `k ≤ #s`. -/
theorem Finset.natCard_isOrderMatching_lt_card_eq {α : Type*} [LinearOrder α] (s : Finset α)
    {k : ℕ} (hk : k ≤ #s) :
    Nat.card {C : Finset (α × α) // s.IsOrderMatching (· < ·) C ∧ #C = k} =
      Nat.stirlingSecond #s (#s - k) := by
  rw [← Set.coe_ofPred, Nat.card_congr ((Finpartition.bijOn_ofPairs s k).equiv _),
    ← card_finpartition_filter_card_parts, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun P ↦ by rw [Set.mem_ofPred_eq]; omega)
