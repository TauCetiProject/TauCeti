/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DenoisingDiffusion.Tweedie
public import TauCeti.Probability.ScoreBasedDiffusion.Denoiser
public import TauCeti.Probability.ScoreBasedDiffusion.NoisingPath
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Two-time laws and backward kernels of Gaussian noising paths

Given a data law `μ₀` and two levels `(c₁, s₁)` and `(c₂, s₂)`, the two-time law
`twoTimeLaw μ₀ c₁ s₁ c₂ s₂` is the joint law on `E × E` obtained by sampling `X₁` from the noised
law at level `(c₁, s₁)` and transitioning to `X₂` through the Gaussian kernel
`gaussianKernel (c₂ / c₁) (s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2)`.

When `c₁ ≠ 0` and `(c₂ / c₁) ^ 2 * s₁ ^ 2 ≤ s₂ ^ 2`, the first and second marginals of the two-time
law are the laws of the data at levels `(c₁, s₁)` and `(c₂, s₂)`. When the transition variance
`v = s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2` is strictly positive, the backward kernel
`backwardKernel μ₀ c₁ s₁ c₂ s₂` is the Gaussian posterior of the first-level law under the
transition kernel. For a finite nonzero data law it is a Markov kernel. With `c₁ ≠ 0` it reverses
the two-time law by Bayes' formula, and with `s₁ ≠ 0` as well it has an explicit Lebesgue density.
If also `c₂ ≠ 0`, its mean and covariance are determined by the score at the second level and
the score's Fréchet derivative.

## Main definitions

* `TauCeti.Probability.twoTimeLaw`: the joint law of a Gaussian noising path at two levels.
* `TauCeti.Probability.backwardKernel`: the backward transition kernel from the second level to
  the first.

## Main results

* `TauCeti.Probability.bind_gaussianKernel_eq_withDensity_smoothedDensity`: the law of the data at
  a level `(c, s)` with `s ≠ 0` has Lebesgue density `smoothedDensity μ₀ c s`.
* `TauCeti.Probability.fst_twoTimeLaw` and `TauCeti.Probability.snd_twoTimeLaw`: the two marginals
  of `twoTimeLaw`.
* `TauCeti.Probability.smoothedDensity_bind_gaussianKernel` and
  `TauCeti.Probability.noisyScore_bind_gaussianKernel`: semigroup consistency of smoothed densities
  and scores between two levels.
* `TauCeti.Probability.backwardKernel_apply`: Bayes' formula for the Lebesgue density of
  `backwardKernel`.
* `TauCeti.Probability.isMarkovKernel_backwardKernel` and
  `TauCeti.Probability.compProd_backwardKernel_eq_map_swap`: the backward kernel is a Markov kernel
  reversing the two-time law.
* `TauCeti.Probability.integral_id_backwardKernel` and
  `TauCeti.Probability.integral_rankOne_sub_backwardKernel`: the mean and covariance of the
  backward kernel in terms of the score at the second level.

## References

* J. Ho, A. Jain and P. Abbeel, *Denoising diffusion probabilistic models*, NeurIPS 2020,
  equation (11).
* Y. Song, J. Sohl-Dickstein, D. P. Kingma, A. Kumar, S. Ermon and B. Poole, *Score-based
  generative modeling through stochastic differential equations*, ICLR 2021.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Smoothed density of a Gaussian kernel pushforward -/

/-- The law of the data at a level `(c, s)` with `s ≠ 0` has Lebesgue density
`smoothedDensity μ₀ c s`. -/
theorem bind_gaussianKernel_eq_withDensity_smoothedDensity
    {μ₀ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ₀] {c s : ℝ} (hs : s ≠ 0) :
    μ₀.bind (gaussianKernel c (s ^ 2)) =
      volume.withDensity fun y ↦ ENNReal.ofReal (smoothedDensity μ₀ c s y) := by
  have h : (gaussianKernel c (s ^ 2) :
      EuclideanSpace ℝ ι → Measure (EuclideanSpace ℝ ι)) =
      fun x ↦ multivariateGaussian (c • x) (s ^ 2 • 1) := by
    funext x
    exact gaussianKernel_apply c (s ^ 2) x
  rw [h, bind_multivariateGaussian_eq_withDensity_smoothedDensity hs]

/-- Semigroup consistency of the smoothed density between two levels: applying the transition
kernel to the first-level law recovers the smoothed density at the second level. -/
theorem smoothedDensity_bind_gaussianKernel
    {μ₀ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ₀]
    {c₁ s₁ c₂ s₂ : ℝ} (hc₁ : c₁ ≠ 0) (hv : (c₂ / c₁) ^ 2 * s₁ ^ 2 < s₂ ^ 2) :
    smoothedDensity (μ₀.bind (gaussianKernel c₁ (s₁ ^ 2)))
        (c₂ / c₁) √(s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) =
      smoothedDensity μ₀ c₂ s₂ := by
  set v := s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2
  have hvpos : 0 < v := sub_pos.2 hv
  have hsq : √v ≠ 0 := (Real.sqrt_pos.2 hvpos).ne'
  have hs₂ : s₂ ≠ 0 := by
    intro h0
    have hnn : 0 ≤ (c₂ / c₁) ^ 2 * s₁ ^ 2 := by positivity
    rw [h0, zero_pow two_ne_zero] at hv
    linarith
  have hwd : volume.withDensity (fun y ↦ ENNReal.ofReal
        (smoothedDensity (μ₀.bind (gaussianKernel c₁ (s₁ ^ 2))) (c₂ / c₁) √v y)) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (smoothedDensity μ₀ c₂ s₂ y)) := by
    rw [← bind_gaussianKernel_eq_withDensity_smoothedDensity hsq, Real.sq_sqrt hvpos.le,
      bind_gaussianKernel_div μ₀ hc₁ hv.le,
      bind_gaussianKernel_eq_withDensity_smoothedDensity hs₂]
  have hae : (fun y ↦ ENNReal.ofReal
        (smoothedDensity (μ₀.bind (gaussianKernel c₁ (s₁ ^ 2))) (c₂ / c₁) √v y)) =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (smoothedDensity μ₀ c₂ s₂ y) :=
    (withDensity_eq_iff_of_sigmaFinite (by fun_prop) (by fun_prop)).1 hwd
  have hae' : smoothedDensity (μ₀.bind (gaussianKernel c₁ (s₁ ^ 2))) (c₂ / c₁) √v =ᵐ[volume]
      smoothedDensity μ₀ c₂ s₂ :=
    hae.mono fun y hy ↦ (ENNReal.ofReal_eq_ofReal_iff (smoothedDensity_nonneg _ _ _ _)
      (smoothedDensity_nonneg _ _ _ _)).1 hy
  exact (Continuous.ae_eq_iff_eq volume (contDiff_smoothedDensity hsq).continuous
    (contDiff_smoothedDensity hs₂).continuous).1 hae'

/-- Semigroup consistency of the score between two levels: the score of the first-level law under
the transition kernel is the score of `μ₀` at the second level. -/
theorem noisyScore_bind_gaussianKernel
    {μ₀ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ₀]
    {c₁ s₁ c₂ s₂ : ℝ} (hc₁ : c₁ ≠ 0) (hv : (c₂ / c₁) ^ 2 * s₁ ^ 2 < s₂ ^ 2) :
    noisyScore (μ₀.bind (gaussianKernel c₁ (s₁ ^ 2)))
        (c₂ / c₁) √(s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) =
      noisyScore μ₀ c₂ s₂ := by
  funext y
  rw [noisyScore_apply, noisyScore_apply, smoothedDensity_bind_gaussianKernel hc₁ hv]

/-! ### Two-time law -/

/-- The joint law on `E × E` of a Gaussian noising path at two levels `(c₁, s₁)` and `(c₂, s₂)`:
the law at `(c₁, s₁)` followed by the transition kernel
`gaussianKernel (c₂ / c₁) (s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2)`. -/
def twoTimeLaw (μ₀ : Measure (EuclideanSpace ℝ ι)) (c₁ s₁ c₂ s₂ : ℝ) :
    Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  (μ₀.bind (gaussianKernel c₁ (s₁ ^ 2))) ⊗ₘ
    gaussianKernel (c₂ / c₁) (s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2)

theorem twoTimeLaw_def (μ₀ : Measure (EuclideanSpace ℝ ι)) (c₁ s₁ c₂ s₂ : ℝ) :
    twoTimeLaw μ₀ c₁ s₁ c₂ s₂ =
      (μ₀.bind (gaussianKernel c₁ (s₁ ^ 2))) ⊗ₘ
        gaussianKernel (c₂ / c₁) (s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) :=
  (rfl)

@[simp]
theorem twoTimeLaw_zero (c₁ s₁ c₂ s₂ : ℝ) :
    twoTimeLaw (0 : Measure (EuclideanSpace ℝ ι)) c₁ s₁ c₂ s₂ = 0 := by
  simp [twoTimeLaw]

instance isFiniteMeasure_twoTimeLaw (μ₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ₀]
    (c₁ s₁ c₂ s₂ : ℝ) : IsFiniteMeasure (twoTimeLaw μ₀ c₁ s₁ c₂ s₂) := by
  rw [twoTimeLaw]
  infer_instance

instance isProbabilityMeasure_twoTimeLaw (μ₀ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ₀] (c₁ s₁ c₂ s₂ : ℝ) :
    IsProbabilityMeasure (twoTimeLaw μ₀ c₁ s₁ c₂ s₂) := by
  rw [twoTimeLaw]
  infer_instance

/-- The first marginal of the two-time law is the law of the data at the first level. -/
@[simp]
theorem fst_twoTimeLaw (μ₀ : Measure (EuclideanSpace ℝ ι)) [SFinite μ₀] (c₁ s₁ c₂ s₂ : ℝ) :
    (twoTimeLaw μ₀ c₁ s₁ c₂ s₂).fst = μ₀.bind (gaussianKernel c₁ (s₁ ^ 2)) := by
  rw [twoTimeLaw, Measure.fst_compProd]

/-- The second marginal of the two-time law is the law of the data at the second level. -/
theorem snd_twoTimeLaw (μ₀ : Measure (EuclideanSpace ℝ ι)) [SFinite μ₀]
    {c₁ s₁ c₂ s₂ : ℝ} (hc₁ : c₁ ≠ 0) (hv : (c₂ / c₁) ^ 2 * s₁ ^ 2 ≤ s₂ ^ 2) :
    (twoTimeLaw μ₀ c₁ s₁ c₂ s₂).snd = μ₀.bind (gaussianKernel c₂ (s₂ ^ 2)) := by
  rw [twoTimeLaw, Measure.snd_compProd, bind_gaussianKernel_div μ₀ hc₁ hv]

/-- When the first noise level is nonzero and the transition variance is positive, the two-time law
is absolutely continuous with respect to Lebesgue measure on the product space. -/
theorem twoTimeLaw_absolutelyContinuous_volume {μ₀ : Measure (EuclideanSpace ℝ ι)}
    {c₁ s₁ c₂ s₂ : ℝ} (hs₁ : s₁ ≠ 0) (hv : (c₂ / c₁) ^ 2 * s₁ ^ 2 < s₂ ^ 2) :
    twoTimeLaw μ₀ c₁ s₁ c₂ s₂ ≪ volume := by
  by_cases hsf : SFinite (μ₀.bind (gaussianKernel c₁ (s₁ ^ 2)))
  swap
  · rw [twoTimeLaw, Measure.compProd_of_not_sfinite _ _ hsf]
    exact Measure.AbsolutelyContinuous.zero _
  have hf : μ₀.bind (gaussianKernel c₁ (s₁ ^ 2)) ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun t ht hvol ↦ ?_
    rw [Measure.bind_apply ht (Kernel.aemeasurable _)]
    refine (lintegral_eq_zero_iff (Kernel.measurable_coe _ ht)).2 (.of_forall fun x ↦ ?_)
    dsimp only
    rw [gaussianKernel_apply,
      multivariateGaussian_smul_one_eq_withDensity_sub (sq_pos_of_ne_zero hs₁)]
    exact withDensity_absolutelyContinuous _ _ hvol
  refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
  rw [twoTimeLaw, Measure.compProd_apply hs,
    lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hs)]
  have hslice : ∀ᵐ x ∂volume, volume (Prod.mk x ⁻¹' s) = 0 :=
    (Measure.measure_prod_null (μ := (volume : Measure (EuclideanSpace ℝ ι)))
      (ν := (volume : Measure (EuclideanSpace ℝ ι))) hs).1 hvol
  have hslice' : ∀ᵐ x ∂(μ₀.bind (gaussianKernel c₁ (s₁ ^ 2))),
      volume (Prod.mk x ⁻¹' s) = 0 := hf hslice
  refine hslice'.mono fun x hx ↦ ?_
  dsimp only
  rw [gaussianKernel_apply, multivariateGaussian_smul_one_eq_withDensity_sub (sub_pos.2 hv)]
  exact withDensity_absolutelyContinuous _ _ hx

/-- For a nonzero finite data measure, Lebesgue measure is absolutely continuous with respect to the
two-time law when the first noise level is nonzero and the transition variance is positive. -/
theorem volume_absolutelyContinuous_twoTimeLaw {μ₀ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ₀] [NeZero μ₀] {c₁ s₁ c₂ s₂ : ℝ} (hs₁ : s₁ ≠ 0)
    (hv : (c₂ / c₁) ^ 2 * s₁ ^ 2 < s₂ ^ 2) :
    (volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) ≪
      twoTimeLaw μ₀ c₁ s₁ c₂ s₂ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_
  rw [twoTimeLaw_def, Measure.compProd_apply hs,
    bind_gaussianKernel_eq_withDensity_smoothedDensity hs₁,
    lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hs)] at hzero
  rw [Filter.EventuallyEq, ae_withDensity_iff (by fun_prop)] at hzero
  simp only [Pi.zero_apply] at hzero
  have hvpos : 0 < s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2 := sub_pos.2 hv
  have hslice : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ ι)), volume (Prod.mk x ⁻¹' s) = 0 := by
    refine hzero.mono fun x hx ↦ ?_
    have hkx := hx (ENNReal.ofReal_ne_zero_iff.2 (smoothedDensity_pos hs₁ x))
    rw [gaussianKernel_apply, multivariateGaussian_smul_one_eq_withDensity_sub hvpos,
      withDensity_apply_eq_zero (by fun_prop)] at hkx
    have hpos : {y : EuclideanSpace ℝ ι |
        0 < multivariateGaussianPDFReal 0 ((s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) • 1)
          (y - (c₂ / c₁) • x)} = Set.univ :=
      Set.eq_univ_iff_forall.2 fun _ ↦
        multivariateGaussianPDFReal_pos (Matrix.PosDef.one.smul hvpos).det_pos _ _
    simpa [hpos] using hkx
  exact (Measure.measure_prod_null (μ := (volume : Measure (EuclideanSpace ℝ ι)))
    (ν := (volume : Measure (EuclideanSpace ℝ ι))) hs).2 hslice

/-- Disintegration of the integral of a product `f z.1 * g z.2` against the two-time law into a
Lebesgue integral against the smoothed density at the first level. -/
theorem integral_mul_twoTimeLaw {μ₀ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ₀]
    {c₁ s₁ c₂ s₂ : ℝ} (hs₁ : s₁ ≠ 0) {f g : EuclideanSpace ℝ ι → ℝ}
    (hint : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ f z.1 * g z.2)
      (twoTimeLaw μ₀ c₁ s₁ c₂ s₂)) :
    ∫ z, f z.1 * g z.2 ∂(twoTimeLaw μ₀ c₁ s₁ c₂ s₂) =
      ∫ x, f x * (∫ y, g y ∂(gaussianKernel (c₂ / c₁) (s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) x)) *
        smoothedDensity μ₀ c₁ s₁ x := by
  rw [twoTimeLaw, Measure.integral_compProd hint]
  simp_rw [integral_const_mul]
  rw [bind_gaussianKernel_eq_withDensity_smoothedDensity hs₁,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (smoothedDensity_nonneg _ _ _ _), smul_eq_mul, mul_comm]

/-! ### Backward kernel -/

/-- The backward transition kernel from level `(c₂, s₂)` to level `(c₁, s₁)`, defined as the
Gaussian posterior of the first-level law under the forward transition kernel. -/
def backwardKernel (μ₀ : Measure (EuclideanSpace ℝ ι)) [SFinite μ₀] (c₁ s₁ c₂ s₂ : ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  gaussianPosterior (μ₀.bind (gaussianKernel c₁ (s₁ ^ 2)))
    (c₂ / c₁) √(s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2)

theorem backwardKernel_def (μ₀ : Measure (EuclideanSpace ℝ ι)) [SFinite μ₀] (c₁ s₁ c₂ s₂ : ℝ) :
    backwardKernel μ₀ c₁ s₁ c₂ s₂ =
      gaussianPosterior (μ₀.bind (gaussianKernel c₁ (s₁ ^ 2)))
        (c₂ / c₁) √(s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) :=
  (rfl)

private theorem backwardKernel_eq_zero_of_eq {μ₀ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ₀] [Nonempty ι] {c₁ s₁ c₂ s₂ : ℝ} (hv : (c₂ / c₁) ^ 2 * s₁ ^ 2 = s₂ ^ 2)
    (y : EuclideanSpace ℝ ι) : backwardKernel μ₀ c₁ s₁ c₂ s₂ y = 0 := by
  rw [backwardKernel_def, gaussianPosterior_apply, gaussianPosteriorMeasure_eq_withDensity,
    sub_eq_zero.2 hv.symm, Real.sqrt_zero, zero_pow two_ne_zero, zero_smul]
  simp [multivariateGaussianPDFReal_zero_covariance]

/-- **Bayes' formula for the backward kernel.** When `c₁ ≠ 0`, `s₁ ≠ 0`, and the transition
variance `v = s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2` is nonnegative, the backward kernel at `y` has
Lebesgue density `x ↦ p₁(x) φ_v(y - (c₂ / c₁) • x) / p₂(y)` (at `v = 0` both sides are `0` when
`ι` is nonempty, and coincide on a singleton when `ι` is empty). -/
theorem backwardKernel_apply {μ₀ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ₀]
    {c₁ s₁ c₂ s₂ : ℝ} (hc₁ : c₁ ≠ 0) (hs₁ : s₁ ≠ 0)
    (hv : (c₂ / c₁) ^ 2 * s₁ ^ 2 ≤ s₂ ^ 2) (y : EuclideanSpace ℝ ι) :
    backwardKernel μ₀ c₁ s₁ c₂ s₂ y =
      volume.withDensity fun x ↦ ENNReal.ofReal
        (smoothedDensity μ₀ c₁ s₁ x *
          multivariateGaussianPDFReal 0 ((s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) • 1)
            (y - (c₂ / c₁) • x) / smoothedDensity μ₀ c₂ s₂ y) := by
  rcases lt_or_eq_of_le hv with hv | hv
  · set v := s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2
    have hvpos : 0 < v := sub_pos.2 hv
    rw [backwardKernel, gaussianPosterior_apply, gaussianPosteriorMeasure_eq_withDensity,
      Real.sq_sqrt hvpos.le, smoothedDensity_bind_gaussianKernel hc₁ hv,
      bind_gaussianKernel_eq_withDensity_smoothedDensity hs₁,
      ← withDensity_mul volume (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (smoothedDensity_nonneg _ _ _ _), mul_div_assoc']
  · have hv0 : s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2 = 0 := sub_eq_zero.2 hv.symm
    by_cases hι : Nonempty ι
    · rw [backwardKernel_eq_zero_of_eq hv, hv0, zero_smul]
      simp [multivariateGaussianPDFReal_zero_covariance]
    · have : IsEmpty ι := not_nonempty_iff.1 hι
      have hm1 : (μ₀.bind (gaussianKernel c₁ (s₁ ^ 2))) Set.univ = μ₀ Set.univ := by
        rw [Measure.bind_apply .univ (Kernel.aemeasurable _)]; simp
      have hsd (μ : Measure (EuclideanSpace ℝ ι)) (c s : ℝ) (z : EuclideanSpace ℝ ι) :
          smoothedDensity μ c s z = (μ Set.univ).toReal := by
        have hpdf (a w : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
            multivariateGaussianPDFReal a B w = (1 : ℝ) := by
          have hB : B = 1 := Subsingleton.elim _ _
          have hw : w - a = 0 := Subsingleton.elim _ _
          simp [multivariateGaussianPDFReal_def, hB, hw]
        simp [smoothedDensity_apply, hpdf, Measure.real]
      rw [backwardKernel_def, gaussianPosterior_apply, gaussianPosteriorMeasure_eq_withDensity,
        hv0, Real.sqrt_zero, zero_pow two_ne_zero, hsd _ _ _ y, hsd μ₀ c₂ s₂ y, hm1,
        bind_gaussianKernel_eq_withDensity_smoothedDensity hs₁,
        ← withDensity_mul volume (by fun_prop) (by fun_prop)]
      congr 1; funext x; dsimp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (smoothedDensity_nonneg _ _ _ _), mul_div_assoc']

/-- The backward kernel is a Markov kernel whenever `μ₀` is finite and nonzero and the transition
variance is strictly positive. -/
theorem isMarkovKernel_backwardKernel {μ₀ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ₀] [NeZero μ₀] {c₁ s₁ c₂ s₂ : ℝ}
    (hv : (c₂ / c₁) ^ 2 * s₁ ^ 2 < s₂ ^ 2) :
    IsMarkovKernel (backwardKernel μ₀ c₁ s₁ c₂ s₂) := by
  exact isMarkovKernel_gaussianPosterior (Real.sqrt_pos.2 (sub_pos.2 hv)).ne'

/-- **Time-reversal disintegration of the two-time law.** Sampling from the second-level law and
then applying `backwardKernel` reproduces the two-time law with coordinates swapped. -/
theorem compProd_backwardKernel_eq_map_swap {μ₀ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ₀] {c₁ s₁ c₂ s₂ : ℝ} (hc₁ : c₁ ≠ 0)
    (hv : (c₂ / c₁) ^ 2 * s₁ ^ 2 < s₂ ^ 2) :
    (μ₀.bind (gaussianKernel c₂ (s₂ ^ 2))) ⊗ₘ backwardKernel μ₀ c₁ s₁ c₂ s₂ =
      (twoTimeLaw μ₀ c₁ s₁ c₂ s₂).map Prod.swap := by
  set v := s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2
  have hvpos : 0 < v := sub_pos.2 hv
  have h := compProd_gaussianPosterior_eq_map_swap
    (μ₀ := μ₀.bind (gaussianKernel c₁ (s₁ ^ 2))) (c := c₂ / c₁)
    (Real.sqrt_pos.2 hvpos).ne'
  rw [Real.sq_sqrt hvpos.le, bind_gaussianKernel_div μ₀ hc₁ hv.le] at h
  exact h

/-- **Mean of the backward kernel.** For `c₁ ≠ 0`, `c₂ ≠ 0`, and positive transition variance
`v = s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2`, the mean of `backwardKernel μ₀ c₁ s₁ c₂ s₂ y` is
`(c₂ / c₁)⁻¹ • (y + v • noisyScore μ₀ c₂ s₂ y)`. -/
theorem integral_id_backwardKernel {μ₀ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ₀] [NeZero μ₀] {c₁ s₁ c₂ s₂ : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hv : (c₂ / c₁) ^ 2 * s₁ ^ 2 < s₂ ^ 2)
    (y : EuclideanSpace ℝ ι) :
    ∫ x, x ∂(backwardKernel μ₀ c₁ s₁ c₂ s₂ y) =
      (c₂ / c₁)⁻¹ • (y + (s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) • noisyScore μ₀ c₂ s₂ y) := by
  set m := c₂ / c₁
  set v := s₂ ^ 2 - m ^ 2 * s₁ ^ 2
  have hm : m ≠ 0 := div_ne_zero hc₂ hc₁
  have hvpos : 0 < v := sub_pos.2 hv
  have hsq : √v ≠ 0 := (Real.sqrt_pos.2 hvpos).ne'
  rw [backwardKernel, gaussianPosterior_apply, integral_id_gaussianPosteriorMeasure]
  have hscore := noisyScore_eq_denoiser
    (μ₀ := μ₀.bind (gaussianKernel c₁ (s₁ ^ 2))) (c := m) hsq y
  rw [Real.sq_sqrt hvpos.le, noisyScore_bind_gaussianKernel hc₁ hv] at hscore
  have h1 : v • noisyScore μ₀ c₂ s₂ y =
      m • denoiser (μ₀.bind (gaussianKernel c₁ (s₁ ^ 2))) m √v y - y := by
    rw [hscore, smul_smul, mul_inv_cancel₀ hvpos.ne', one_smul]
  have h2 : m • denoiser (μ₀.bind (gaussianKernel c₁ (s₁ ^ 2))) m √v y =
      y + v • noisyScore μ₀ c₂ s₂ y := by
    rw [h1, add_sub_cancel]
  rw [← h2, inv_smul_smul₀ hm]

/-- **Covariance of the backward kernel.** For `c₁ ≠ 0`, `c₂ ≠ 0`, and nonnegative transition
variance `v = s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2`, the covariance operator of
`backwardKernel μ₀ c₁ s₁ c₂ s₂ y` is `(v / m ^ 2) • (1 + v • fderiv ℝ (noisyScore μ₀ c₂ s₂) y)`,
where `m = c₂ / c₁`. At `v = 0` both sides vanish (`backwardKernel` is zero in positive dimension
and `EuclideanSpace ℝ ι` is a point when `ι` is empty). -/
theorem integral_rankOne_sub_backwardKernel {μ₀ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ₀] [NeZero μ₀] {c₁ s₁ c₂ s₂ : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hv : (c₂ / c₁) ^ 2 * s₁ ^ 2 ≤ s₂ ^ 2)
    (y : EuclideanSpace ℝ ι) :
    ∫ x, InnerProductSpace.rankOne ℝ
        (x - (c₂ / c₁)⁻¹ • (y + (s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) • noisyScore μ₀ c₂ s₂ y))
        (x - (c₂ / c₁)⁻¹ • (y + (s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) • noisyScore μ₀ c₂ s₂ y))
        ∂(backwardKernel μ₀ c₁ s₁ c₂ s₂ y) =
      ((s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) / (c₂ / c₁) ^ 2) •
        (ContinuousLinearMap.id ℝ _ +
          (s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) • fderiv ℝ (noisyScore μ₀ c₂ s₂) y) := by
  rcases lt_or_eq_of_le hv with hv | hv
  · set m := c₂ / c₁
    set v := s₂ ^ 2 - m ^ 2 * s₁ ^ 2
    have hm : m ≠ 0 := div_ne_zero hc₂ hc₁
    have hvpos : 0 < v := sub_pos.2 hv
    have hsq : √v ≠ 0 := (Real.sqrt_pos.2 hvpos).ne'
    have hmean : m⁻¹ • (y + v • noisyScore μ₀ c₂ s₂ y) =
        denoiser (μ₀.bind (gaussianKernel c₁ (s₁ ^ 2))) m √v y := by
      rw [← integral_id_backwardKernel hc₁ hc₂ hv y, backwardKernel, gaussianPosterior_apply,
        integral_id_gaussianPosteriorMeasure]
    rw [hmean, backwardKernel, gaussianPosterior_apply,
      integral_rankOne_sub_denoiser_gaussianPosteriorMeasure]
    have hf := (hasFDerivAt_noisyScore (μ₀ := μ₀.bind (gaussianKernel c₁ (s₁ ^ 2)))
      (c := m) hsq y).fderiv
    rw [Real.sq_sqrt hvpos.le, noisyScore_bind_gaussianKernel hc₁ hv] at hf
    rw [hf, smul_smul, mul_inv_cancel₀ hvpos.ne', one_smul, add_sub_cancel, smul_smul]
    have hcancel : (v / m ^ 2) * (m ^ 2 / v) = 1 := by field_simp
    rw [hcancel, one_smul]
  · have hv0 : s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2 = 0 := sub_eq_zero.2 hv.symm
    have hrhs0 : ((s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) / (c₂ / c₁) ^ 2) •
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) +
          (s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) • fderiv ℝ (noisyScore μ₀ c₂ s₂) y) = 0 := by
      rw [hv0, zero_div]
      ext w
      simp
    rw [hrhs0]
    by_cases hι : Nonempty ι
    · simp [backwardKernel_eq_zero_of_eq hv]
    · have : IsEmpty ι := not_nonempty_iff.1 hι
      have : Subsingleton (EuclideanSpace ℝ ι) := (WithLp.equiv 2 (ι → ℝ)).injective.subsingleton
      simp [sub_eq_zero.2 (Subsingleton.elim _ _)]

end TauCeti.Probability
