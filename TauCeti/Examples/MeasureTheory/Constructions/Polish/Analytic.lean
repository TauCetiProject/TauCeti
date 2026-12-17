/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.MeasureTheory.Constructions.Polish.Analytic

/-!
# Regression examples: continuous images of Baire space

Equality on `ℝ` has a closed, hence analytic, graph, so `ℝ` is a continuous image of Baire
space. The parametrization needs a point: on the empty type equality, a reflexive relation, has an
empty and so analytic graph, but no map from Baire space to the empty type exists.
-/

open MeasureTheory

-- Equality on `ℝ` has an analytic graph, so `ℝ` is a continuous image of Baire space.
example : ∃ f : (ℕ → ℕ) → ℝ, Continuous f ∧ Function.Surjective f :=
  exists_nat_nat_continuous_surjective_of_analyticSet (R := (· = ·)) (fun _ => rfl)
    (isClosed_diagonal (X := ℝ)).analyticSet

-- Without a point the parametrization fails: equality on the empty type has an analytic graph, but
-- Baire space has no map to the empty type.
example : AnalyticSet {p : Empty × Empty | p.1 = p.2} ∧
    ¬ ∃ f : (ℕ → ℕ) → Empty, Continuous f ∧ Function.Surjective f :=
  ⟨by simpa only [Set.eq_empty_of_isEmpty] using analyticSet_empty,
    fun ⟨f, _, _⟩ => (f fun _ => 0).elim⟩
