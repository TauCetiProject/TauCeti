/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Order.Basic

/-!
# Contractibility of the closed unit ball and of intervals

The closed unit ball of a real seminormed space is convex and nonempty, hence contractible by
Mathlib's `Convex.contractibleSpace`. This file records the fact as an instance, so that
contractibility of the closed unit ball, the model cell of a CW complex, is found by instance
search. Mathlib's `Metric.contractibleSpace_closedBall` covers a general radius, but needs the
side condition `0 ≤ r`, which instance search cannot discharge.

A nonempty linear order `Y` with an order embedding `j : Y ↪o ℝ` of order-connected range is
homeomorphic to the convex set `range j`, so it is contractible as well.

## Main declarations

* `Metric.contractibleSpace_closedBall_one`: the closed unit ball is contractible.
* `OrderEmbedding.contractibleSpace_of_ordConnected`: a nonempty linear order that embeds in `ℝ`
  with order-connected range is contractible.
-/

public section

namespace Metric

/-- The closed unit ball of a real seminormed space is contractible, being convex. -/
instance contractibleSpace_closedBall_one {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {x : E} : ContractibleSpace (closedBall x 1) :=
  (convex_closedBall x 1).contractibleSpace ⟨x, mem_closedBall_self zero_le_one⟩

end Metric

/-- A nonempty linear order `Y`, with its order topology, that embeds in `ℝ` by an order embedding
`j` with order-connected range is contractible: it is homeomorphic to the convex set `range j`. -/
theorem OrderEmbedding.contractibleSpace_of_ordConnected {Y : Type*} [LinearOrder Y]
    [TopologicalSpace Y] [OrderTopology Y] [Nonempty Y] (j : Y ↪o ℝ)
    (hj : (Set.range j).OrdConnected) : ContractibleSpace Y :=
  have : ContractibleSpace (Set.range j) := hj.convex.contractibleSpace (Set.range_nonempty j)
  (j.isEmbedding_of_ordConnected hj).toHomeomorph.contractibleSpace
