/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Examples.Topology.Dendrite.Frontier
import TauCeti.Topology.Dendrite.MengerOrder
import TauCeti.Topology.MengerOrder.Circle

/-!
# Order and complementary components in dendrites and in the circle

* A point of a dendrite has order at most `0` if and only if its complement is empty.
* The complement of the centre of the infinite star has infinitely many components.
* The complement of a point of the circle has one component, and the point does not have order at
  most `1`. So in a compact, connected, locally connected metrizable space the order of a point can
  be larger than the number of components of its complement.
-/

public section

open Set

namespace TauCeti.Examples.Dendrite

/-- A point of a dendrite has order at most `0` if and only if its complement is empty. -/
example {X : Type*} [TopologicalSpace X] [DendriteSpace X] {x : X} :
    HasMengerOrderLE x 0 ↔ ({x}ᶜ : Set X) = ∅ := by
  rw [DendriteSpace.hasMengerOrderLE_iff, Nat.cast_zero, nonpos_iff_eq_zero,
    ENat.card_eq_zero_iff_empty, ConnectedComponents.isEmpty_iff_isEmpty, isEmpty_coe_sort]

/-- The complement of the centre of the infinite star has infinitely many components. -/
example {x : infiniteStar} (hx : (x : ℕ → ℝ) = 0) :
    Infinite (ConnectedComponents ({x}ᶜ : Set infiniteStar)) := by
  rw [← not_finite_iff_infinite, ← DendriteSpace.exists_hasMengerOrderLE_iff_finite]
  exact fun ⟨n, hn⟩ ↦ not_hasMengerOrderLE_of_eq_zero hx n hn

/-- The complement of a point of the circle has one component, and the point does not have order at
most `1`. -/
example (z : Circle) :
    ENat.card (ConnectedComponents ({z}ᶜ : Set Circle)) = 1 ∧ ¬ HasMengerOrderLE z 1 := by
  have := isConnected_iff_connectedSpace.1 (Circle.isPathConnected_compl_singleton z).isConnected
  exact ⟨ENat.card_eq_one_iff_unique.2 (nonempty_unique _), by simp⟩

end TauCeti.Examples.Dendrite
