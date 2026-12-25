/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Order.Hom.Set

/-!
# Order embeddings with order-connected range

An order embedding `j : Y ↪o α` whose range is order-connected identifies `Y` with an interval of
`α`, so `Y` inherits order properties of `α` that pass to intervals. Images of order-connected sets
under such an embedding are treated in `TauCeti.Order.Interval.Set.OrdConnected`, and the topology
of `Y` in `TauCeti.Topology.Order.OrderEmbedding`.

* `OrderEmbedding.denselyOrdered_of_ordConnected`: if `α` is densely ordered, so is `Y`.
-/

public section

open Set

/-- If an order embedding into a densely ordered linear order has order-connected range, then its
domain is densely ordered. -/
theorem OrderEmbedding.denselyOrdered_of_ordConnected {Y α : Type*} [LinearOrder Y] [LinearOrder α]
    [DenselyOrdered α] (j : Y ↪o α) (hj : (range j).OrdConnected) : DenselyOrdered Y :=
  have := hj
  (denselyOrdered_iff_of_orderIsoClass j.orderIso).2 inferInstance
