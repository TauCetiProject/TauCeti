/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DenoisingDiffusion.ForwardChain
public import TauCeti.Probability.ScoreBasedDiffusion.TwoTimeLaw

/-!
# The exact reverse step of the forward chain

For a noise schedule `β` with `0 < β s < 1` and a step `t ≥ 1`, one step of the forward chain
draws `x_{t-1}` from the marginal `q_{t-1} = forwardMarginal μ₀ β (t - 1)` and then `x_t` from
`noiseKernel (1 - β t) x_{t-1}`. The exact reverse step is the conditional law of `x_{t-1}` given
`x_t`. This file identifies it with the backward kernel of the two-time law at the levels
`(√a_{t-1}, √(1 - a_{t-1}))` and `(√a_t, √(1 - a_t))`, where `a = alphaBar β`, and specializes
the description of that kernel to the forward chain. Write `α_t = 1 - β t`.

* The joint law of `(x_t, x_{t-1})` is `q_t ⊗ₘ B`, where `B` is that backward kernel.
* For `t ≥ 2`, `B x` is the Gaussian `N(x / √α_t, β t / α_t)` tilted by the logarithm of the
  density of `q_{t-1}`.
* The mean of `B x` is `(1 / √α_t) (x - (β t / √(1 - a_t)) ε*_t(x))`, where
  `ε*_t = scoreNoise μ₀ β t` is the ideal noise predictor `-√(1 - a_t) ∇ log q_t`. This is the
  noise-prediction form of the mean of a model step of Ho, Jain and Abbeel, evaluated at `ε*_t`.
* The mean squared distance of `B x` to `x / √α_t`, averaged over `x ~ q_t`, is `d β t / α_t`,
  where `d` is the dimension.

These are the ingredients for comparing the exact reverse step with an isotropic Gaussian model
step of variance `β t / α_t`.

## Main definitions

* `TauCeti.Probability.scoreNoise`: the ideal noise predictor at step `t`.

## Main results

* `TauCeti.Probability.twoTimeLaw_alphaBar`: the two-time law at consecutive levels of the
  forward chain is the law of two consecutive states.
* `TauCeti.Probability.forwardMarginal_compProd_backwardKernel`: the exact reverse step
  disintegrates the law of `(x_t, x_{t-1})` over `q_t`.
* `TauCeti.Probability.backwardKernel_alphaBar_eq_tilted`: the exact reverse step is a tilted
  Gaussian.
* `TauCeti.Probability.integral_id_backwardKernel_alphaBar`: its mean in terms of `scoreNoise`.
* `TauCeti.Probability.lintegral_lintegral_enorm_sub_smul_sq_backwardKernel_alphaBar`: its
  averaged second moment about `x / √α_t`.

## References

* J. Ho, A. Jain and P. Abbeel, *Denoising diffusion probabilistic models*, NeurIPS 2020,
  equations (11) and (12).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ℕ → ℝ} {t : ℕ}

/-- The ideal noise predictor at step `t`: `ε*_t = -√(1 - a_t) ∇ log q_t`, where `q_t` is the
time-`t` marginal of the forward chain started at `μ₀` and `a = alphaBar β`. It minimizes the
noise-prediction loss of a denoising diffusion model (`noisePrediction_minimizer` at the signal
scale `√a_t` and noise scale `√(1 - a_t)`). -/
def scoreNoise (μ₀ : Measure (EuclideanSpace ℝ ι)) (β : ℕ → ℝ) (t : ℕ)
    (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (-√(1 - alphaBar β t)) • noisyScore μ₀ √(alphaBar β t) √(1 - alphaBar β t) y

theorem scoreNoise_def (μ₀ : Measure (EuclideanSpace ℝ ι)) (β : ℕ → ℝ) (t : ℕ)
    (y : EuclideanSpace ℝ ι) :
    scoreNoise μ₀ β t y =
      (-√(1 - alphaBar β t)) • noisyScore μ₀ √(alphaBar β t) √(1 - alphaBar β t) y :=
  (rfl)

@[fun_prop]
theorem measurable_scoreNoise (μ₀ : Measure (EuclideanSpace ℝ ι)) (β : ℕ → ℝ) (t : ℕ) :
    Measurable (scoreNoise μ₀ β t) := by
  simp_rw [funext (scoreNoise_def μ₀ β t)]
  exact (measurable_noisyScore μ₀ _ _).const_smul (-√(1 - alphaBar β t))

/-- The levels of the forward chain at the consecutive times `t - 1` and `t`: their ratio is
`√(1 - β t)`, the transition variance between them is `β t`, and the signal scales are
nonzero. -/
private theorem alphaBar_levels (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s < 1) (ht : 1 ≤ t) :
    √(alphaBar β (t - 1)) ≠ 0 ∧ √(alphaBar β t) ≠ 0 ∧
      √(alphaBar β t) / √(alphaBar β (t - 1)) = √(1 - β t) ∧
      √(1 - alphaBar β t) ^ 2 - √(1 - β t) ^ 2 * √(1 - alphaBar β (t - 1)) ^ 2 = β t := by
  have hβ' (s : ℕ) (hs : 1 ≤ s) : 0 ≤ β s ∧ β s ≤ 1 := ⟨(hβ s hs).1, (hβ s hs).2.le⟩
  have hpos (s : ℕ) : 0 < √(alphaBar β s) :=
    Real.sqrt_pos.2 (alphaBar_pos (fun s hs ↦ (hβ s hs).2) s)
  have hbt := hβ t ht
  refine ⟨(hpos _).ne', (hpos _).ne', ?_, ?_⟩
  · rw [sqrt_alphaBar_eq_sub_one_mul (by lia) hbt.2.le, mul_div_cancel_left₀ _ (hpos _).ne']
  · rw [Real.sq_sqrt (sub_nonneg.2 (alphaBar_le_one hβ' t)),
      Real.sq_sqrt (sub_nonneg.2 hbt.2.le),
      Real.sq_sqrt (sub_nonneg.2 (alphaBar_le_one hβ' (t - 1))), alphaBar_eq_sub_one_mul (by lia)]
    ring

/-- The marginal of the forward chain at time `t` as the law of the data at the level
`(√a_t, √(1 - a_t))`, where `a_t = alphaBar β t`. -/
private theorem forwardMarginal_eq_bind_gaussianKernel (μ₀ : Measure (EuclideanSpace ℝ ι))
    (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s ≤ 1) (t : ℕ) :
    forwardMarginal μ₀ β t =
      μ₀.bind (gaussianKernel √(alphaBar β t) (√(1 - alphaBar β t) ^ 2)) := by
  rw [forwardMarginal_def, noiseKernel_eq_gaussianKernel,
    Real.sq_sqrt (sub_nonneg.2 (alphaBar_le_one hβ t))]

/-- The two-time law at the levels of the forward chain at the consecutive times `t - 1` and
`t` is the law of the states `(x_{t-1}, x_t)`: `x_{t-1}` drawn from the marginal at time
`t - 1`, followed by one noising step. -/
theorem twoTimeLaw_alphaBar (μ₀ : Measure (EuclideanSpace ℝ ι))
    (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s < 1) (ht : 1 ≤ t) :
    twoTimeLaw μ₀ √(alphaBar β (t - 1)) √(1 - alphaBar β (t - 1)) √(alphaBar β t)
        √(1 - alphaBar β t) =
      forwardMarginal μ₀ β (t - 1) ⊗ₘ noiseKernel (1 - β t) := by
  obtain ⟨-, -, hm, hv⟩ := alphaBar_levels hβ ht
  have hβ' (s : ℕ) (hs : 1 ≤ s) : 0 ≤ β s ∧ β s ≤ 1 := ⟨(hβ s hs).1, (hβ s hs).2.le⟩
  rw [twoTimeLaw_def, hm, hv, forwardMarginal_def, noiseKernel_eq_gaussianKernel,
    noiseKernel_eq_gaussianKernel, sub_sub_cancel,
    Real.sq_sqrt (sub_nonneg.2 (alphaBar_le_one hβ' (t - 1)))]

/-- **The exact reverse step disintegrates the pair law.** Drawing `x_t` from the marginal at
time `t` and then `x_{t-1}` from the backward kernel between the levels of times `t - 1` and `t`
gives the law of `(x_t, x_{t-1})` along the forward chain. -/
theorem forwardMarginal_compProd_backwardKernel (μ₀ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure μ₀] (hβ : ∀ s, 1 ≤ s → 0 < β s ∧ β s < 1) (ht : 1 ≤ t) :
    forwardMarginal μ₀ β t ⊗ₘ backwardKernel μ₀ √(alphaBar β (t - 1))
        √(1 - alphaBar β (t - 1)) √(alphaBar β t) √(1 - alphaBar β t) =
      (forwardMarginal μ₀ β (t - 1) ⊗ₘ noiseKernel (1 - β t)).map Prod.swap := by
  have hβ' (s : ℕ) (hs : 1 ≤ s) : 0 ≤ β s ∧ β s < 1 := ⟨(hβ s hs).1.le, (hβ s hs).2⟩
  have hβ'' (s : ℕ) (hs : 1 ≤ s) : 0 ≤ β s ∧ β s ≤ 1 := ⟨(hβ s hs).1.le, (hβ s hs).2.le⟩
  obtain ⟨hc₁, -, hm, hv⟩ := alphaBar_levels hβ' ht
  have h := compProd_backwardKernel_eq_map_swap (μ₀ := μ₀) (s₁ := √(1 - alphaBar β (t - 1)))
    (s₂ := √(1 - alphaBar β t)) hc₁ (by rw [hm, ← sub_pos, hv]; exact (hβ t ht).1)
  rwa [twoTimeLaw_alphaBar μ₀ hβ' ht, ← forwardMarginal_eq_bind_gaussianKernel μ₀ hβ''] at h

/-- **The exact reverse step is a tilted Gaussian.** For `t ≥ 2`, the backward kernel between the
levels of times `t - 1` and `t` at `x` is the Gaussian `N(x / √α_t, (β t / α_t) • 1)`, with
`α_t = 1 - β t`, tilted by the logarithm of the density of the marginal at time `t - 1`. -/
theorem backwardKernel_alphaBar_eq_tilted (μ₀ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure μ₀] [NeZero μ₀] (hβ : ∀ s, 1 ≤ s → 0 < β s ∧ β s < 1) (ht : 2 ≤ t)
    (x : EuclideanSpace ℝ ι) :
    backwardKernel μ₀ √(alphaBar β (t - 1)) √(1 - alphaBar β (t - 1)) √(alphaBar β t)
        √(1 - alphaBar β t) x =
      (multivariateGaussian ((√(1 - β t))⁻¹ • x) ((β t / (1 - β t)) • 1)).tilted fun y ↦
        Real.log (smoothedDensity μ₀ √(alphaBar β (t - 1)) √(1 - alphaBar β (t - 1)) y) := by
  have hβ' (s : ℕ) (hs : 1 ≤ s) : 0 ≤ β s ∧ β s < 1 := ⟨(hβ s hs).1.le, (hβ s hs).2⟩
  have hβ'' (s : ℕ) (hs : 1 ≤ s) : 0 ≤ β s ∧ β s ≤ 1 := ⟨(hβ s hs).1.le, (hβ s hs).2.le⟩
  obtain ⟨hc₁, hc₂, hm, hv⟩ := alphaBar_levels hβ' (by lia : 1 ≤ t)
  have hs₁ : √(1 - alphaBar β (t - 1)) ≠ 0 :=
    (Real.sqrt_pos.2 (sub_pos.2 (alphaBar_lt_one hβ'' (by lia) (hβ (t - 1) (by lia)).1))).ne'
  rw [backwardKernel_eq_tilted hc₁ hc₂ hs₁ (by rw [hm, ← sub_pos, hv]; exact (hβ t (by lia)).1),
    hm, hv, Real.sq_sqrt (sub_nonneg.2 (hβ t (by lia)).2.le)]

/-- **The mean of the exact reverse step.** For `t ≥ 1`, the mean of the backward kernel between
the levels of times `t - 1` and `t` at `x` is `(1 / √α_t) (x - (β t / √(1 - a_t)) ε*_t(x))`,
with `α_t = 1 - β t`, `a_t = alphaBar β t` and `ε*_t = scoreNoise μ₀ β t`. -/
theorem integral_id_backwardKernel_alphaBar (μ₀ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure μ₀] [NeZero μ₀] (hβ : ∀ s, 1 ≤ s → 0 < β s ∧ β s < 1) (ht : 1 ≤ t)
    (x : EuclideanSpace ℝ ι) :
    ∫ y, y ∂(backwardKernel μ₀ √(alphaBar β (t - 1)) √(1 - alphaBar β (t - 1))
        √(alphaBar β t) √(1 - alphaBar β t) x) =
      (√(1 - β t))⁻¹ • (x - (β t / √(1 - alphaBar β t)) • scoreNoise μ₀ β t x) := by
  have hβ' (s : ℕ) (hs : 1 ≤ s) : 0 ≤ β s ∧ β s < 1 := ⟨(hβ s hs).1.le, (hβ s hs).2⟩
  have hβ'' (s : ℕ) (hs : 1 ≤ s) : 0 ≤ β s ∧ β s ≤ 1 := ⟨(hβ s hs).1.le, (hβ s hs).2.le⟩
  obtain ⟨hc₁, hc₂, hm, hv⟩ := alphaBar_levels hβ' ht
  have hs : √(1 - alphaBar β t) ≠ 0 :=
    (Real.sqrt_pos.2 (sub_pos.2 (alphaBar_lt_one hβ'' ht (hβ t ht).1))).ne'
  rw [integral_id_backwardKernel hc₁ hc₂ (by rw [hm, ← sub_pos, hv]; exact (hβ t ht).1), hm, hv,
    scoreNoise_def, smul_smul, mul_neg, neg_smul, sub_neg_eq_add, div_mul_cancel₀ _ hs]

/-- **The averaged second moment of the exact reverse step.** For `t ≥ 1` and a probability
measure `μ₀`, the mean squared distance of the backward kernel at `x` to `x / √α_t`, averaged
over the marginal `x ~ q_t` at time `t`, is `d β t / α_t`, where `α_t = 1 - β t` and `d` is the
dimension. -/
theorem lintegral_lintegral_enorm_sub_smul_sq_backwardKernel_alphaBar
    (μ₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ₀]
    (hβ : ∀ s, 1 ≤ s → 0 < β s ∧ β s < 1) (ht : 1 ≤ t) :
    ∫⁻ x, ∫⁻ y, ‖y - (√(1 - β t))⁻¹ • x‖ₑ ^ 2
        ∂(backwardKernel μ₀ √(alphaBar β (t - 1)) √(1 - alphaBar β (t - 1)) √(alphaBar β t)
          √(1 - alphaBar β t) x) ∂(forwardMarginal μ₀ β t) =
      ENNReal.ofReal (Fintype.card ι * (β t / (1 - β t))) := by
  have hβ' (s : ℕ) (hs : 1 ≤ s) : 0 ≤ β s ∧ β s < 1 := ⟨(hβ s hs).1.le, (hβ s hs).2⟩
  have hβ'' (s : ℕ) (hs : 1 ≤ s) : 0 ≤ β s ∧ β s ≤ 1 := ⟨(hβ s hs).1.le, (hβ s hs).2.le⟩
  obtain ⟨hc₁, hc₂, hm, hv⟩ := alphaBar_levels hβ' ht
  have h := lintegral_lintegral_enorm_sub_smul_sq_backwardKernel (μ₀ := μ₀) hc₁ hc₂
    (by rw [hm, ← sub_pos, hv]; exact (hβ t ht).1)
  rwa [hm, hv, Real.sq_sqrt (sub_nonneg.2 (hβ t ht).2.le), measure_univ, mul_one,
    ← forwardMarginal_eq_bind_gaussianKernel μ₀ hβ''] at h

end TauCeti.Probability
