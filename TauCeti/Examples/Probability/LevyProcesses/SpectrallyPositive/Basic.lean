/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.LevyTriplet
public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Basic
public import TauCeti.Probability.LevyProcesses.Subordinator
public import TauCeti.Probability.Process.MonotoneAE
public import TauCeti.Probability.Process.Poisson.Filtered

/-!
# Examples: spectrally positive Lévy processes

Checks for `TauCeti.IsSpectrallyPositive`:

* The drift `t ↦ -c t` with `c > 0` is spectrally positive.
* Brownian motion with measurable coordinates and drift, `t ↦ B t + μ t`, is spectrally positive.
* A Poisson process is not spectrally positive.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.SpectrallyPositive

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- For `c > 0`, the drift `t ↦ -c t` is spectrally positive. -/
example [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c) :
    IsSpectrallyPositive (fun t (_ : Ω) ↦ -c * t) P := by
  refine (IsLevyProcess.drift (-c) (P := P)).isSpectrallyPositive_of_ae_continuous
    (ae_of_all _ fun _ ↦ by fun_prop) fun hmono ↦ ?_
  obtain ⟨_, h⟩ := hmono.exists
  exact absurd (h (zero_le_one : (0 : ℝ≥0) ≤ 1)) (by simpa using hc)

/-- Brownian motion with measurable coordinates and drift, `t ↦ B t + μ t`, is spectrally
positive. -/
example {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (μ : ℝ) :
    IsSpectrallyPositive (fun t ω ↦ B t ω + μ * t) P := by
  have hX : IsLevyProcess (fun t ω ↦ B t ω + μ * t) P := by
    simpa [add_comm] using (IsLevyProcess.of_isBrownianReal hB hm).affine μ 1
  have hT : HasLevyTriplet (P.map ((fun t ω ↦ B t ω + μ * t) 1)) (LevyTriplet.gaussian μ 1) := by
    simpa [add_comm] using hB.hasLevyTriplet_map_const_add_const_mul μ 1
  have hnot : ¬ ∀ᵐ ω ∂P, Monotone fun t ↦ B t ω + μ * t := fun hmono ↦ by
    have hzero : (1 : ℝ≥0) = 0 := by
      simpa using ((hX.ae_monotone_iff hT).1 hmono).1
    exact one_ne_zero hzero
  exact hX.isSpectrallyPositive_of_ae_continuous (hB.cont.mono fun _ h ↦ by fun_prop) hnot

/-- A Poisson process is not spectrally positive. -/
example {ℱ : Filtration ℝ≥0 mΩ} {α : ℝ≥0} {N : ℝ≥0 → Ω → ℝ}
    (hN : IsFilteredPoissonProcess ℱ α N P) : ¬ IsSpectrallyPositive N P := fun h ↦
  h.not_ae_monotone <| ae_monotone_of_ae_le_of_isRightContinuous
    (fun _ _ hst ↦ hN.ae_le hst) (h.isLevyProcess.ae_isCadlag.mono fun _ h ↦ h.isRightContinuous)

end TauCeti.Examples.SpectrallyPositive
