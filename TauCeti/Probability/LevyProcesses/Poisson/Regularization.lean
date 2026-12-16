/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.Poisson.Basic
public import TauCeti.Probability.Process.Poisson.Regularization

/-!
# The regularized Poisson process is a Lévy process

A Poisson process has a natural-valued modification all of whose paths are simple counting paths,
whose real cast is a Poisson process for the null-augmented filtration
(`TauCeti.Probability.IsFilteredPoissonProcess.exists_isSimpleCountingPath_version`). That cast is
a Lévy process in law, and its paths are càdlàg, so it is a Lévy process.

## Main results

* `TauCeti.Probability.IsFilteredPoissonProcess.exists_isLevyProcess_version`: a Poisson process has
  a natural-valued modification, all of whose paths are simple counting paths, whose real cast is
  both a Poisson process and a Lévy process.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability.IsFilteredPoissonProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {α : ℝ≥0}
  {N : ℝ≥0 → Ω → ℝ}

/-- **The regularized Poisson process is a Lévy process.** A Poisson process has a natural-valued
modification, all of whose paths are simple counting paths, whose real cast is a Poisson process of
the same rate for the null-augmented filtration and a Lévy process. -/
theorem exists_isLevyProcess_version (h : IsFilteredPoissonProcess ℱ α N P) :
    ∃ M : ℝ≥0 → Ω → ℕ, (∀ t, (fun ω ↦ (M t ω : ℝ)) =ᵐ[P] N t) ∧
      (∀ ω, IsSimpleCountingPath (M · ω)) ∧
      IsFilteredPoissonProcess (Filtration.ambientNullAugmentation P ℱ) α
        (fun t ω ↦ (M t ω : ℝ)) P ∧ IsLevyProcess (fun t ω ↦ (M t ω : ℝ)) P := by
  obtain ⟨M, -, hM, hae, hP⟩ := h.exists_isSimpleCountingPath_version
  exact ⟨M, hae, hM, hP, hP.isLevyProcessInLaw, ae_of_all _ fun ω ↦ (hM ω).isCadlag_natCast⟩

end TauCeti.Probability.IsFilteredPoissonProcess
