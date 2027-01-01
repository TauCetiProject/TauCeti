/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.LevyIto
public import TauCeti.Probability.LevyProcesses.Poisson.Basic
import TauCeti.Probability.LevyProcesses.Jump.Poisson

/-!
# Examples: the Lévy–Itô decomposition

Worked instances of the Lévy–Itô decomposition `X = G + M + L` of `TauCeti.levyGaussianPart`.

* A process with continuous paths, such as Brownian motion with drift, is its own Gaussian part.
* The Gaussian part of a Poisson process of rate `α` with càdlàg paths is almost surely the drift
  `α t` at all times `t`: the jumps, of size `1`, are compensated.
* The compensated sum of the small jumps of a Poisson process `N` of rate `α` with càdlàg paths is
  almost surely `N t - α t` at all times `t`.

The definition of a Poisson process, `TauCeti.Probability.IsFilteredPoissonProcess`, does not
constrain its paths, so their regularity is a separate hypothesis.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.LevyIto

variable {Ω : Type*}

-- A process with continuous paths has no jumps, and is its own Gaussian part.
example {X : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous (X · ω)) : levyGaussianPart X 0 = X :=
  funext₂ fun t ω ↦ levyGaussianPart_zero_measure_of_continuous (hc ω) t

section Poisson

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {α : ℝ≥0}
  {N : ℝ≥0 → Ω → ℝ}

-- The Gaussian part of a Poisson process of rate `α` with càdlàg paths is almost surely `α t` at
-- all times `t`.
example (hN : IsFilteredPoissonProcess ℱ α N P) (hc : ∀ ω, IsCadlag (N · ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, levyGaussianPart N (α • Measure.dirac 1) t ω = α * t := by
  have hX : IsLevyProcess N P := ⟨hN.isLevyProcessInLaw, ae_of_all _ hc⟩
  have hT : HasLevyTriplet (P.map (N 1)) (.poisson α) := by simpa using hN.hasLevyTriplet_map_eval 1
  simpa using hX.ae_forall_levyGaussianPart_eq_drift_mul hc hT (by simp)

-- The Lévy measure `α δ₁` of such a process does not charge `{|r| > 1}`. So almost surely it has no
-- large jumps, and the compensated sum of its small jumps is `N t - α t` at all times `t`.
example (hN : IsFilteredPoissonProcess ℱ α N P) (hc : ∀ ω, IsCadlag (N · ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      compensatedSmallJumps (levyJumpMeasure N) (α • Measure.dirac 1) t ω = N t ω - α * t := by
  have hX : IsLevyProcess N P := ⟨hN.isLevyProcessInLaw, ae_of_all _ hc⟩
  have hT : HasLevyTriplet (P.map (N 1)) (.poisson α) := by simpa using hN.hasLevyTriplet_map_eval 1
  have hL := (hX.isPoissonRandomMeasure_levyJumpMeasure hc hT).ae_eq_zero
    (A := Set.univ ×ˢ {r : ℝ | 1 < |r|}) (by simp [Measure.prod_prod])
  filter_upwards [hX.ae_forall_levyGaussianPart_eq_drift_mul hc hT (by simp), hL] with ω hω hL t
  have h0 : largeJumpSum (levyJumpMeasure N) t ω = 0 := by
    rw [largeJumpSum_def]
    exact setIntegral_measure_zero _
      (measure_mono_null (Set.prod_mono (Set.subset_univ _) subset_rfl) hL)
  have h := levyGaussianPart_add_compensatedSmallJumps_add_largeJumpSum N (α • .dirac 1) t ω
  have hG : levyGaussianPart N (α • Measure.dirac 1) t ω = α * t := by simpa using hω t
  rw [h0, hG] at h
  linarith

end Poisson

end TauCeti.Examples.LevyIto
