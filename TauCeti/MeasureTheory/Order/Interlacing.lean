/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import TauCeti.Order.Fin.Interlacing

/-!
# Measurability of strict interlacing

Let `α` be a linear order with a second countable topology in which `≤` is closed, and with a
σ-algebra that contains the open sets. The pairs `(η, θ)` with `θᵢ₊₁ < ηᵢ < θᵢ` for every `i < n`
form a measurable set, and so do the tuples `η` that strictly interlace a fixed `θ` and the tuples
`θ` that a fixed `η` strictly interlaces.

## Main results

* `TauCeti.measurableSet_strictInterlacingPairs`: the set of strictly interlacing pairs is
  measurable.
* `TauCeti.measurableSet_setOf_strictInterlacing_left`,
  `TauCeti.measurableSet_setOf_strictInterlacing_right`: its sections for a fixed `θ` and for a
  fixed `η`.
* `TauCeti.measurableSet_setOf_strictInterlacing_left'`: the tuples `η` with `θᵢ < ηᵢ < θᵢ₊₁` for
  every `i`, for a fixed `θ`.
-/

public section

open OrderDual Set

namespace TauCeti

variable {α : Type*} [TopologicalSpace α] [LinearOrder α] [OrderClosedTopology α]
  [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]

/-- The set of strictly interlacing pairs is measurable. -/
theorem measurableSet_strictInterlacingPairs (n : ℕ) :
    MeasurableSet (strictInterlacingPairs α n) := by
  have h : strictInterlacingPairs α n = {z | ∀ i, z.2 i.succ < z.1 i ∧ z.1 i < z.2 i.castSucc} :=
    Set.ext fun _ ↦ mem_strictInterlacingPairs_iff
  simp only [h, ofPred_forall, ofPred_and]
  exact .iInter fun i ↦ (measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))

variable {n : ℕ}

/-- The tuples that strictly interlace a fixed `θ` in decreasing order form a measurable set. -/
theorem measurableSet_setOf_strictInterlacing_left (θ : Fin (n + 1) → α) :
    MeasurableSet {η : Fin n → α | ∀ i, θ i.succ < η i ∧ η i < θ i.castSucc} :=
  (measurable_prodMk_right (y := θ) (measurableSet_strictInterlacingPairs n)).congr
    (Set.ext fun _ ↦ mem_strictInterlacingPairs_iff)

/-- The tuples that a fixed `η` strictly interlaces in decreasing order form a measurable set. -/
theorem measurableSet_setOf_strictInterlacing_right (η : Fin n → α) :
    MeasurableSet {θ : Fin (n + 1) → α | ∀ i, θ i.succ < η i ∧ η i < θ i.castSucc} :=
  (measurable_prodMk_left (x := η) (measurableSet_strictInterlacingPairs n)).congr
    (Set.ext fun _ ↦ mem_strictInterlacingPairs_iff)

/-- The tuples that strictly interlace a fixed `θ` in increasing order form a measurable set. This
is `TauCeti.measurableSet_setOf_strictInterlacing_left` for the dual order. -/
theorem measurableSet_setOf_strictInterlacing_left' (θ : Fin (n + 1) → α) :
    MeasurableSet {η : Fin n → α | ∀ i, θ i.castSucc < η i ∧ η i < θ i.succ} :=
  (measurableSet_setOf_strictInterlacing_left (toDual ∘ θ)).congr
    (Set.ext fun _ ↦ forall_congr' fun _ ↦ and_comm)

end TauCeti
