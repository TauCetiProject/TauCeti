/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import TauCeti.Order.Fin.Interlacing

import TauCeti.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurability of strict interlacing

Let `α` be a preorder with a topology and with a σ-algebra that contains the open sets. If the
principal upper and lower sets of `α` are closed, then for a fixed `η` the tuples `θ` with
`θᵢ₊₁ < ηᵢ < θᵢ` for every `i < n` form a measurable set. If the topology is second countable and
the relation `≤` is closed, then so do the pairs `(η, θ)` with this property.

## Main results

* `TauCeti.measurableSet_strictInterlacingPairs`: the set of strictly interlacing pairs is
  measurable.
* `TauCeti.measurableSet_setOf_strictInterlacing_right`: its section for a fixed `η`.
-/

public section

open Set

namespace TauCeti

variable {α : Type*} [TopologicalSpace α] [Preorder α] [MeasurableSpace α] [OpensMeasurableSpace α]

/-- The set of strictly interlacing pairs is measurable. -/
theorem measurableSet_strictInterlacingPairs [OrderClosedTopology α] [SecondCountableTopology α]
    (n : ℕ) : MeasurableSet (strictInterlacingPairs α n) := by
  have hset : strictInterlacingPairs α n =
      ⋂ i, {z | z.2 i.succ < z.1 i} ∩ {z | z.1 i < z.2 i.castSucc} := by
    ext z
    simp
  rw [hset]
  exact .iInter fun i ↦ (measurableSet_lt_of_preorder (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt_of_preorder (by fun_prop) (by fun_prop))

/-- The tuples that a fixed `η` strictly interlaces in decreasing order form a measurable set. -/
theorem measurableSet_setOf_strictInterlacing_right [ClosedIciTopology α] [ClosedIicTopology α]
    {n : ℕ} (η : Fin n → α) :
    MeasurableSet {θ : Fin (n + 1) → α | ∀ i, θ i.succ < η i ∧ η i < θ i.castSucc} := by
  simp only [lt_iff_le_not_ge, ofPred_forall, ofPred_and]
  exact .iInter fun i ↦
    ((measurable_pi_apply _ measurableSet_Iic).inter
      (measurable_pi_apply _ measurableSet_Ici).compl).inter
    ((measurable_pi_apply _ measurableSet_Ici).inter
      (measurable_pi_apply _ measurableSet_Iic).compl)

end TauCeti
