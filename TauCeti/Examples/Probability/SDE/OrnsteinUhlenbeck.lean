/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.SDE.OrnsteinUhlenbeck
import TauCeti.Probability.Distributions.Gaussian.MeanVariance

/-!
# Checks for the Ornstein–Uhlenbeck equation

Three cases of the covariance of a strong solution `X` of `dX = -θ X dt + σ dW`.

* **The noise.** Started at `0`, for `θ ≠ 0` and `s ≤ t`, the covariance of `X s` and `X t` is
  `σ² e^{-θ (t - s)} (1 - e^{-2 θ s}) / (2 θ)`
  (`TauCeti.Examples.OrnsteinUhlenbeck.covariance_of_initial_zero`).
* **No drift.** For `θ = 0` it is `σ² s`, the covariance of `σ W`
  (`TauCeti.Examples.OrnsteinUhlenbeck.covariance_of_drift_zero`).
* **The stationary solution.** For `θ > 0` and a centred Gaussian initial value of variance
  `σ² / (2 θ)` it is `σ² e^{-θ |t - s|} / (2 θ)`
  (`TauCeti.Examples.OrnsteinUhlenbeck.covariance_of_hasLaw_gaussianReal`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Real
open scoped NNReal

namespace TauCeti.Examples.OrnsteinUhlenbeck

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W X : ℝ≥0 → Ω → ℝ} {θ σ : ℝ} {ξ : Ω → ℝ} {s t : ℝ≥0}

/-- The covariance of the noise `σ ∫₀ᵗ e^{-θ (t - r)} dW r`, which is the solution started at `0`.
-/
theorem covariance_of_initial_zero (hW : IsFilteredPreBrownianReal ℱ W P) (hθ : θ ≠ 0)
    (hX : IsStrongSolution ℱ P W (fun _ x ↦ -θ * x) (fun _ _ ↦ σ) 0 X) (hst : s ≤ t) :
    cov[X s, X t; P] =
      σ ^ 2 * exp (-θ * (t - s)) * (1 - exp (-2 * θ * s)) / (2 * θ) := by
  have he : exp (-θ * (s + t)) = exp (-θ * (t - s)) * exp (-2 * θ * s) := by
    rw [← exp_add]; ring_nf
  rw [hX.covariance_ornsteinUhlenbeck_of_ne_zero hW hθ .zero,
    abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst)), variance_zero, he]
  ring

/-- Without drift, the covariance of the solution started at `0` is that of `σ W`. -/
theorem covariance_of_drift_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hX : IsStrongSolution ℱ P W (fun _ _ ↦ 0) (fun _ _ ↦ σ) 0 X) (hst : s ≤ t) :
    cov[X s, X t; P] = σ ^ 2 * s := by
  have hX' : IsStrongSolution ℱ P W (fun _ x ↦ -0 * x) (fun _ _ ↦ σ) 0 X := by simpa using hX
  rw [hX'.covariance_ornsteinUhlenbeck hW .zero, variance_zero, min_eq_left hst]
  simp [Measure.real]

/-- The covariance of the solution started from the stationary law. -/
theorem covariance_of_hasLaw_gaussianReal (hW : IsFilteredPreBrownianReal ℱ W P) (hθ : 0 < θ)
    (hX : IsStrongSolution ℱ P W (fun _ x ↦ -θ * x) (fun _ _ ↦ σ) ξ X)
    (hξ : HasLaw ξ (gaussianReal 0 (σ ^ 2 / (2 * θ)).toNNReal) P) :
    cov[X s, X t; P] = σ ^ 2 * exp (-θ * |(t : ℝ) - s|) / (2 * θ) := by
  rw [hX.covariance_ornsteinUhlenbeck_of_variance_eq hW hθ.ne']
  · ring
  · rw [hξ.variance_gaussianReal, Real.coe_toNNReal _ (by positivity)]

end TauCeti.Examples.OrnsteinUhlenbeck
