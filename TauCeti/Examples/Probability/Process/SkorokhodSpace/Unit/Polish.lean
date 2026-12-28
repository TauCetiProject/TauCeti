/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Skorokhod.Representation
import TauCeti.Probability.Process.SkorokhodSpace.Unit.Complete
import TauCeti.Probability.Process.SkorokhodSpace.Unit.Polish
import TauCeti.Topology.Baire.Perfect

/-!
# Checks: the Skorokhod space of the unit interval is Polish

These examples check `TauCeti.Probability.Process.SkorokhodSpace.Unit.Polish`.

* `D([0,1]; ℝ)` is Polish, although Billingsley's J1 metric on it is not complete.
* The state space `(0, 1)`, which is Polish but not complete for its distance, gives a Polish space
  of paths.
* `D([0,1]; ℚ)` is separable but not Polish: its constant paths form a closed copy of `ℚ`.
* For a Polish state space, convergence in law of random paths on the unit interval is realized by
  almost sure convergence in the J1 topology.
-/

open Filter MeasureTheory Set TauCeti.CadlagUnit TopologicalSpace Topology

namespace TauCeti.Examples.SkorokhodUnitPolish

/-- `D([0,1]; ℝ)` is Polish, but not complete for Billingsley's metric. -/
example : PolishSpace (CadlagUnit ℝ) ∧ ¬CompleteSpace (CadlagUnit ℝ) :=
  ⟨inferInstance, fun h ↦ not_subsingleton ℝ (completeSpace_iff_subsingleton.1 h)⟩

/-- The distance of the state space need not be complete. -/
example : PolishSpace (CadlagUnit (Ioo (0 : ℝ) 1)) :=
  polishSpace_iff.2 isOpen_Ioo.polishSpace

/-- The constant paths of `D([0,1]; ℚ)` form a closed copy of `ℚ`. -/
example : IsClosedEmbedding (const : ℚ → CadlagUnit ℚ) :=
  isClosedEmbedding_const

/-- `D([0,1]; ℚ)` is separable but not Polish, since `ℚ` is not Polish. -/
example : SeparableSpace (CadlagUnit ℚ) ∧ ¬PolishSpace (CadlagUnit ℚ) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have := polishSpace_iff.1 h
  exact (uncountable_of_perfectSpace ℚ).not_countable inferInstance

/-- Skorokhod's representation theorem for laws on `D([0,1]; E)`. -/
example {E : Type*} [PseudoEMetricSpace E] [PolishSpace E]
    {P : ℕ → ProbabilityMeasure (CadlagUnit E)} {Q : ProbabilityMeasure (CadlagUnit E)}
    (h : Tendsto P atTop (𝓝 Q)) :
    ∃ (Y : ℕ → unitInterval → CadlagUnit E) (Y₀ : unitInterval → CadlagUnit E),
      (∀ n, Measurable (Y n)) ∧ Measurable Y₀ ∧
      (∀ n, (volume : Measure unitInterval).map (Y n) = P n) ∧
      (volume : Measure unitInterval).map Y₀ = Q ∧
      ∀ᵐ ω, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y₀ ω)) :=
  ProbabilityMeasure.exists_tendsto_ae_of_tendsto h

end TauCeti.Examples.SkorokhodUnitPolish
