/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.FirstPassage
import TauCeti.Probability.LevyProcesses.Cauchy
import TauCeti.Probability.LevyProcesses.Poisson.Basic
import TauCeti.Probability.Process.MonotoneAE

/-!
# Examples: first-passage times of Lévy processes

Worked instances of `TauCeti.IsLevyProcessInLaw.ae_continuousAt_firstPassage` and
`TauCeti.IsLevyProcessInLaw.ae_continuousAt_firstPassage_zero_iff`.

* The Cauchy process passes above `0` immediately, so at every given level its first-passage time is
  almost surely J1-continuous.
* The Poisson process of rate `α` stays at `0` until time `1` with probability `exp (-α) > 0`. So it
  does not pass above `0` immediately, and its first-passage time above `0` is not almost surely
  J1-continuous. This includes the zero process, for `α = 0`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.Examples.LevyFirstPassage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → Cadlag ℝ}

/-- **The Cauchy process.** The first-passage time above every level `a` is almost surely
J1-continuous. -/
example (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P)
    (hY1 : P.map (fun ω ↦ Y ω 1) = cauchyMeasure 0 1) (a : ℝ) :
    ∀ᵐ ω ∂P, ContinuousAt (Cadlag.firstPassage a) (Y ω) :=
  hY.ae_continuousAt_firstPassage
    (hY.ae_firstPassage_zero_eq_zero_of_map_eq_cauchyMeasure one_ne_zero hY1) a

/-- **The Poisson process.** The first-passage time above `0` is not almost surely J1-continuous at
a Poisson process, whatever its rate `α ≥ 0` is. -/
example {ℱ : Filtration ℝ≥0 mΩ} {α : ℝ≥0}
    (hY : IsFilteredPoissonProcess ℱ α (fun t ω ↦ Y ω t) P) :
    ¬∀ᵐ ω ∂P, ContinuousAt (Cadlag.firstPassage 0) (Y ω) := by
  rw [hY.isLevyProcessInLaw.ae_continuousAt_firstPassage_zero_iff]
  intro h
  have hmono := ae_monotone_of_ae_le_of_isRightContinuous (fun s t hst ↦ hY.ae_le hst)
    (.of_forall fun ω ↦ (Y ω).isCadlag.isRightContinuous)
  have hstay : P.real {ω | Y ω 1 = 0} = 0 := by
    rw [measureReal_def, measure_eq_zero_iff_ae_notMem.2, ENNReal.toReal_zero]
    filter_upwards [h, hmono] with ω hω hm h1
    have hle : ((1 : ℝ≥0) : ℝ≥0∞) ≤ (Y ω).firstPassage 0 :=
      Cadlag.le_firstPassage_of_runningSup_le
        (((Y ω).runningSup_le_iff).2 fun s hs ↦ (hm hs).trans_eq h1)
    simp [hω] at hle
  exact (Real.exp_pos _).ne' ((hY.measureReal_eval_eq_zero 1).symm.trans hstay)

end TauCeti.Examples.LevyFirstPassage
