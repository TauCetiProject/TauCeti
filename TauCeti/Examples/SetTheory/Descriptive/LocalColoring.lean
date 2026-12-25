/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.SetTheory.Descriptive.EZero
import TauCeti.SetTheory.Descriptive.LocalColoring
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Regression examples: smoothness from a local coloring

For `F = E` the relation `F ∖ E` is empty, the constant coloring colors it, and the conclusion is
the hypothesis that `E` is smooth. For `E₀` below the smooth relation `⊤`, the theorem shows that
the complement of `E₀` has no countable Borel coloring, since `E₀` is not smooth.
-/

open MeasureTheory TauCeti

-- For `F = E` the constant coloring colors the empty relation `F ∖ E`.
example {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (E : Setoid X) (hE : AnalyticSet {p : X × X | E p.1 p.2})
    (hEc : AnalyticSet {p : X × X | ¬ E p.1 p.2}) (hs : E.IsSmooth) : E.IsSmooth :=
  E.isSmooth_of_hasCountableBorelColoring hE hEc le_rfl hs
    (SetRel.hasCountableBorelColoring_iff.2
      ⟨fun _ => 0, measurable_const, fun _ _ h => (h.2 h.1).elim⟩)

-- The complement of `E₀` has no countable Borel coloring.
example : ¬ SetRel.HasCountableBorelColoring {p : (ℕ → Bool) × (ℕ → Bool) | ¬ eZero p.1 p.2} := by
  intro hc
  refine not_isSmooth_eZero <| eZero.isSmooth_of_hasCountableBorelColoring
    measurableSet_eZero.analyticSet measurableSet_eZero.compl.analyticSet le_top
    Setoid.isSmooth_top ?_
  simpa [Setoid.top_def] using hc
