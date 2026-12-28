/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.SDE.StrongSolution.Basic
import TauCeti.Probability.BrownianMotion.Integral.Ito.Gronwall
import TauCeti.Probability.Process.Filtration.Progressive

/-!
# Stability of strong solutions in the initial value

Let `X` and `Y` be strong solutions of `dX = b(t, X) dt + σ(t, X) dW` driven by the same filtered
pre-Brownian motion, with initial values `ξ` and `η`. If on `(0, T]` the coefficients `b` and `σ`
are Lipschitz in space with constants `L₁` and `L₂`, then
`E sup_(t ≤ T) |X t - Y t|² ≤ 3 E|ξ - η|² exp ((3 T L₁² + 12 L₂²) T)`.
For `ξ = η` this is pathwise uniqueness
(`TauCeti.Probability.IsStrongSolution.indist_of_lipschitz`).

Neither initial value needs to have any moments, and no growth condition on the coefficients is
needed.

## Main results

* `TauCeti.Probability.IsStrongSolution.lintegral_iSup_eNorm_sub_sq_le`: the stability estimate.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §5.2.B, Theorem 2.5.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W X Y : ℝ≥0 → Ω → ℝ} {b σ : ℝ≥0 → ℝ → ℝ} {ξ η : Ω → ℝ} {T L₁ L₂ : ℝ≥0}

/-- **Stability in the initial value.** Let `X` and `Y` be strong solutions driven by the same
filtered pre-Brownian motion, with initial values `ξ` and `η`. If for almost every `t ∈ (0, T]` the
coefficients `b t` and `σ t` are Lipschitz with constants `L₁` and `L₂`, then
`E sup_(t ≤ T) |X t - Y t|² ≤ 3 E|ξ - η|² exp ((3 T L₁² + 12 L₂²) T)`. If `ξ - η` is not square
integrable, the right-hand side is infinite. -/
theorem IsStrongSolution.lintegral_iSup_eNorm_sub_sq_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hb : ∀ᵐ t ∂timeMeasure T, LipschitzWith L₁ (b t))
    (hσ : ∀ᵐ t ∂timeMeasure T, LipschitzWith L₂ (σ t))
    (hX : IsStrongSolution ℱ P W b σ ξ X) (hY : IsStrongSolution ℱ P W b σ η Y) :
    ∫⁻ ω, (⨆ t ≤ T, ‖X t ω - Y t ω‖ₑ) ^ 2 ∂P ≤ 3 * (∫⁻ ω, ‖ξ ω - η ω‖ₑ ^ 2 ∂P) *
      ENNReal.ofReal (Real.exp ((3 * T * L₁ ^ 2 + 12 * L₂ ^ 2) * T)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨H, I, hI, hH, hXeq⟩ := hX.exists_isItoIntegral
  obtain ⟨K, J, hJ, hK, hYeq⟩ := hY.exists_isItoIntegral
  have hdrift {ζ : Ω → ℝ} {Z : ℝ≥0 → Ω → ℝ} (hZ : IsStrongSolution ℱ P W b σ ζ Z) :
      AEMeasurable (fun p : ℝ≥0 × Ω ↦ b p.1 (Z p.1 p.2)) ((timeMeasure T).prod P) :=
    (hZ.measurable_drift.comp (measurable_fst.prodMk
      hZ.isStronglyProgressive.stronglyMeasurable_uncurry.measurable)).aemeasurable
  refine (hI.sub hJ).lintegral_iSup_eNorm_sq_le_of_abs_le (Z := fun t ω ↦ X t ω - Y t ω)
    (ζ := fun ω ↦ ξ ω - η ω) (β := fun s ω ↦ b s (X s ω) - b s (Y s ω)) hW ?_
    ((hdrift hX).sub (hdrift hY)) ?_ ?_
  · filter_upwards [hXeq, hYeq, hX.ae_integrable_drift, hY.ae_integrable_drift]
      with ω h₁ h₂ i₁ i₂ t _
    rw [integral_sub (i₁ t) (i₂ t), Pi.sub_apply, Pi.sub_apply, h₁, h₂]
    ring
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb] with p hp
    exact hp.dist_le_mul _ _
  · filter_upwards [hH T, hK T, Measure.quasiMeasurePreserving_fst.ae hσ] with p h₁ h₂ hp
    simp only [Function.uncurry] at h₁ h₂
    rw [Pi.sub_apply, Pi.sub_apply, ← h₁, ← h₂]
    exact hp.dist_le_mul _ _

end TauCeti.Probability
