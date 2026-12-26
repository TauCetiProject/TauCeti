/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Gaussian
public import TauCeti.Probability.LevyProcesses.Poisson.Basic
public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Basic
public import TauCeti.Probability.LevyProcesses.Subordinator
public import TauCeti.Probability.Process.MonotoneAE

/-!
# Examples: spectrally positive Lévy processes

Checks for `TauCeti.IsSpectrallyPositive`:

* The drift `t ↦ -c t` with `c > 0` is spectrally positive.
* Brownian motion with drift, `t ↦ B t + μ t`, is spectrally positive.
* A Poisson process with càdlàg paths minus a drift, `t ↦ N t - c t` with `c > 0`, is spectrally
  positive.
* A Poisson process is not spectrally positive.
-/

public section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped NNReal Topology

namespace TauCeti.Examples.SpectrallyPositive

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- For `c > 0`, the drift `t ↦ -c t` is spectrally positive. -/
example [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c) :
    IsSpectrallyPositive (fun t (_ : Ω) ↦ -c * t) P := by
  refine (IsLevyProcess.drift (-c) (P := P)).isSpectrallyPositive_of_ae_continuous
    (ae_of_all _ fun _ ↦ by fun_prop) fun hmono ↦ ?_
  obtain ⟨_, h⟩ := hmono.exists
  exact absurd (h (zero_le_one : (0 : ℝ≥0) ≤ 1)) (by simpa using hc)

/-- Brownian motion with drift `t ↦ B t + μ t` is spectrally positive. -/
example {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (μ : ℝ) :
    IsSpectrallyPositive (fun t ω ↦ B t ω + μ * t) P := by
  have hX : IsLevyProcess (fun t ω ↦ B t ω + μ * t) P := by
    simpa [add_comm] using (IsLevyProcess.of_isBrownianReal hB hm).affine μ 1
  have hT : HasLevyTriplet (P.map ((fun t ω ↦ B t ω + μ * t) 1)) (LevyTriplet.gaussian μ 1) := by
    have hmap : P.map (fun ω ↦ B 1 ω + μ * (1 : ℝ≥0)) = gaussianReal μ 1 := by
      simpa using (gaussianReal_add_const (hB.hasLaw_eval 1) μ).map_eq
    rw [hmap]
    exact hasLevyTriplet_gaussianReal μ 1
  have hnot : ¬ ∀ᵐ ω ∂P, Monotone fun t ↦ B t ω + μ * t := fun hmono ↦ by
    have hzero : (1 : ℝ≥0) = 0 := by
      simpa using ((hX.ae_monotone_iff hT).1 hmono).1
    exact one_ne_zero hzero
  exact hX.isSpectrallyPositive_of_ae_continuous (hB.cont.mono fun _ h ↦ by fun_prop) hnot

/-- A Poisson process with càdlàg paths minus a drift `c > 0` is spectrally positive. -/
example {ℱ : Filtration ℝ≥0 mΩ} {α : ℝ≥0} {N : ℝ≥0 → Ω → ℝ}
    (hN : IsFilteredPoissonProcess ℱ α N P) (hcad : ∀ᵐ ω ∂P, IsCadlag (N · ω))
    {c : ℝ} (hc : 0 < c) :
    IsSpectrallyPositive (fun t ω ↦ N t ω - c * t) P where
  isLevyProcess := by
    simpa [neg_add_eq_sub] using
      (⟨hN.isLevyProcessInLaw, hcad⟩ : IsLevyProcess N P).affine (-c) 1
  ae_leftLim_le := by
    have hNmono : ∀ᵐ ω ∂P, Monotone fun t ↦ N t ω :=
      ae_monotone_of_ae_le_of_isRightContinuous
        (fun _ _ hst ↦ hN.ae_le hst) (hcad.mono fun _ h ↦ h.isRightContinuous)
    filter_upwards [hNmono] with ω hω t
    rcases eq_or_neBot (𝓝[<] t) with hbot | hne
    · rw [leftLim_eq_of_eq_bot _ hbot]
    · have hlim : Function.leftLim (fun s ↦ N s ω - c * s) t =
          Function.leftLim (fun s ↦ N s ω) t - c * t := by
        refine leftLim_eq_of_tendsto ?_
        exact (hω.tendsto_leftLim t).sub
          (((continuous_const.mul NNReal.continuous_coe).tendsto t).mono_left
            nhdsWithin_le_nhds)
      rw [hlim]
      exact sub_le_sub_right (hω.leftLim_le le_rfl) (c * t)
  not_ae_monotone := by
    intro hmono
    have hmeas0 : P {ω | N 1 ω = 0} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hmono, hN.eval_zero_ae_eq_zero] with ω hω h0
      intro h1
      have hle := hω (zero_le_one : (0 : ℝ≥0) ≤ 1)
      simp [h0, h1] at hle
      linarith
    have hpos := hN.measureReal_eval_eq_zero 1
    have hzero : (0 : ℝ) = Real.exp (-(α * 1)) := by
      simpa [Measure.real, hmeas0] using hpos
    exact (Real.exp_pos (-(α * 1))).ne' hzero.symm

/-- A Poisson process is not spectrally positive. -/
example {ℱ : Filtration ℝ≥0 mΩ} {α : ℝ≥0} {N : ℝ≥0 → Ω → ℝ}
    (hN : IsFilteredPoissonProcess ℱ α N P) : ¬ IsSpectrallyPositive N P := fun h ↦
  h.not_ae_monotone <| ae_monotone_of_ae_le_of_isRightContinuous
    (fun _ _ hst ↦ hN.ae_le hst) (h.isLevyProcess.ae_isCadlag.mono fun _ h ↦ h.isRightContinuous)

end TauCeti.Examples.SpectrallyPositive
