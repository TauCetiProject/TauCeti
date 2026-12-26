/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.ContinuousPaths
import TauCeti.Probability.BrownianMotion.LevyTriplet
import TauCeti.Probability.LevyProcesses.Modification
import TauCeti.Probability.LevyProcesses.Poisson.Basic
import TauCeti.Probability.Process.Poisson.Existence

/-!
# Examples: Lévy processes with continuous paths

Worked instances of `TauCeti.IsLevyProcess.ae_continuous_iff` and
`TauCeti.IsLevyProcess.isBrownianReal_sub_div`.

* Brownian motion with drift `b` and variance `σ²`, `t ↦ b t + σ B t`, has Lévy measure `0` and
  continuous paths, and for `σ ≠ 0` its normalization is a Brownian motion.
* The Poisson process of rate `α` has the Lévy measure `α δ₁`, and its paths are almost surely
  continuous only if `α = 0`.
* The deterministic drift `t ↦ b t` has Lévy measure `0` and continuous paths, but `σ² = 0`, and
  its normalization `(b t - b t) / √0 = 0` is not a Brownian motion: the hypothesis `σ² ≠ 0` cannot
  be dropped from `TauCeti.IsLevyProcess.isBrownianReal_sub_div`.
* The càdlàg hypothesis cannot be dropped from `TauCeti.IsLevyProcess.ae_continuous_iff`: some
  Lévy process in law has Lévy measure `0` and no continuous path.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.LevyContinuousPaths

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Brownian motion with drift -/

section Brownian

variable {B : ℝ≥0 → Ω → ℝ}

-- `b t + σ B t` has continuous paths, because its Lévy measure is `0`.
example (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (b σ : ℝ) :
    ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 ↦ b * t + σ * B t ω :=
  (((IsLevyProcess.of_isBrownianReal hB hm).affine b σ).ae_continuous_iff
    (by simpa using hB.hasLevyTriplet_map_const_add_const_mul b σ)).2
      (LevyTriplet.gaussian_levyMeasure b _)

-- For `σ ≠ 0`, the normalization of `b t + σ B t` is a Brownian motion.
example (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (b : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    IsBrownianReal (fun t ω ↦ (b * t + σ * B t ω - b * t) / √(σ ^ 2)) P := by
  have h := ((IsLevyProcess.of_isBrownianReal hB hm).affine b σ).isBrownianReal_sub_div
    (by simpa using hB.hasLevyTriplet_map_const_add_const_mul b σ)
    (LevyTriplet.gaussian_levyMeasure b _) (by simpa [← NNReal.coe_ne_zero] using hσ)
  simpa using h

end Brownian

/-! ### The Poisson process -/

-- A Poisson process with càdlàg paths has almost surely continuous paths only at rate `0`.
example {ℱ : Filtration ℝ≥0 mΩ} {α : ℝ≥0} {N : ℝ≥0 → Ω → ℝ}
    (hN : IsFilteredPoissonProcess ℱ α N P) (hc : ∀ᵐ ω ∂P, IsCadlag (N · ω)) :
    (∀ᵐ ω ∂P, Continuous (N · ω)) ↔ α = 0 := by
  have hX : IsLevyProcess N P := ⟨hN.isLevyProcessInLaw, hc⟩
  rw [hX.ae_continuous_iff (hN.hasLevyTriplet_map_eval 1), LevyTriplet.poisson_levyMeasure]
  simp

-- So there is a Lévy process whose paths are not almost surely continuous.
example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ),
    IsLevyProcess X P ∧ ¬ ∀ᵐ ω ∂P, Continuous (X · ω) := by
  obtain ⟨Ω, _, P, K, _, hP, hpath⟩ := exists_isFilteredPoissonProcess 1
  have hX : IsLevyProcess (fun t ω ↦ (K t ω : ℝ)) P :=
    ⟨hP.isLevyProcessInLaw, ae_of_all _ fun ω ↦ (hpath ω).isCadlag_natCast⟩
  exact ⟨Ω, _, P, _, hX, by simp [hX.ae_continuous_iff (hP.hasLevyTriplet_map_eval 1)]⟩

/-! ### The deterministic drift -/

-- The drift has Lévy measure `0`, Gaussian variance `0` and continuous paths.
example [IsProbabilityMeasure P] (b : ℝ) :
    HasLevyTriplet (P.map fun _ ↦ b * (1 : ℝ≥0)) (LevyTriplet.gaussian b 0) ∧
      ∀ᵐ _ ∂P, Continuous fun t : ℝ≥0 ↦ b * t := by
  have hT : HasLevyTriplet (P.map fun _ ↦ b * (1 : ℝ≥0)) (LevyTriplet.gaussian b 0) := by simp
  exact ⟨hT, ((IsLevyProcess.drift b).ae_continuous_iff hT).2
    (LevyTriplet.gaussian_levyMeasure b 0)⟩

-- Its normalization is the zero process, which is not a Brownian motion.
example (b : ℝ) :
    ¬ IsBrownianReal (fun t (_ : Ω) ↦ (b * t - (LevyTriplet.gaussian b 0).drift * t) /
      √(LevyTriplet.gaussian b 0).gaussVar) P := by
  intro h
  have h1 := (h.hasLaw_eval 1).variance_eq
  simp only [sub_self, zero_div, LevyTriplet.gaussian_drift, variance_id_gaussianReal,
    ← Pi.zero_def, variance_zero] at h1
  exact zero_ne_one h1

/-! ### A Lévy process in law without continuous paths -/

-- Lévy measure `0` does not give continuous paths without the càdlàg hypothesis.
example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (T : LevyTriplet),
    IsLevyProcessInLaw X P ∧ HasLevyTriplet (P.map (X 1)) T ∧ T.levyMeasure = 0 ∧
      ∀ ω, ¬ Continuous (X · ω) := by
  obtain ⟨Ω, _, P, X, hX, hT, hrc⟩ := exists_isLevyProcessInLaw_forall_not_isRightContinuous
  exact ⟨Ω, _, P, X, _, hX, hT, LevyTriplet.gaussian_levyMeasure 0 0,
    fun ω hω ↦ (hrc ω).1 hω.isRightContinuous⟩

end TauCeti.Examples.LevyContinuousPaths
