/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Doubling.Maximal
import TauCeti.Dynamics.Ergodic.Action.UniformVisits

/-!
# Frequent visits to compact families of translates

For a compact set `C`, select a subset with arbitrarily small loss of measure.
For each positive threshold `r`, a compact set `V` makes the fraction of visits
outside `V • C` at most `r` for every selected point and every positive index.
The windows form a doubling family.
-/

public section

open Filter MeasureTheory Set
open scoped Pointwise ENNReal Topology

namespace MeasureTheory

variable {H X : Type*} [Group H] [MeasurableSpace H] [MeasurableSpace X]
  [TopologicalSpace H] [SigmaCompactSpace H]
  [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X] [MulAction H X]
  [ContinuousSMul H X] {m : Measure H} {F : ℕ → Set H} {D : ℝ≥0∞}
  {μ : Measure X} [IsFiniteMeasure μ] {C : Set X}

namespace DoublingFamily

variable [IsTopologicalGroup H] [T2Space H] [BorelSpace H] [MeasurableSMul₂ H X]
  [m.IsMulRightInvariant] [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure]
  (h : DoublingFamily m F D) (μ : Measure X) [IsFiniteMeasure μ] [SMulInvariantMeasure H X μ]

include h

/-- For a doubling family, choose a subset of the compact set `C` with loss of measure
below `ε`. For each `r > 0`, the subset has a uniform bound `r` on the fraction of
each positive window spent outside the compact family of translates `V • C`. -/
theorem exists_uniform_visits (hc : IsCompact C) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ Q ⊆ C, μ (C \ Q) < ε ∧ ∀ r : ℝ≥0∞, 0 < r →
      ∃ V : Set H, IsCompact V ∧ ∀ x ∈ Q, ∀ n, 0 < n →
        m (F n ∩ (· • x) ⁻¹' (V • C)ᶜ) ≤ r * m (F n) := by
  exact exists_uniform_visits_of_maximal_ineq (ENNReal.mul_ne_top h.finite h.finite)
    (fun {_} ha r ↦ h.maximal_ineq ha r) hc hε

end DoublingFamily

end MeasureTheory
