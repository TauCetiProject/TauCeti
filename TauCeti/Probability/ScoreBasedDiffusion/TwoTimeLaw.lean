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
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Isotropic
import TauCeti.Probability.Kernel.Composition.MeasureComp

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
the score's Fréchet derivative. With `c₂ ≠ 0` and `s₁ ≠ 0` it is the Gaussian
`N((c₂ / c₁)⁻¹ • y, (v / (c₂ / c₁) ^ 2) • 1)` tilted by the logarithm of the first-level density,
and for a probability measure `μ₀` its mean squared distance to `(c₂ / c₁)⁻¹ • y` averages to
`d v / (c₂ / c₁) ^ 2` over the second-level law, where `d` is the dimension.

## Main definitions

* `TauCeti.Probability.twoTimeLaw`: the joint law of a Gaussian noising path at two levels.
* `TauCeti.Probability.backwardKernel`: the backward transition kernel from the second level to
  the first.

## Main results

* `TauCeti.Probability.fst_twoTimeLaw` and `TauCeti.Probability.snd_twoTimeLaw`: the two marginals
  of `twoTimeLaw`.
* `TauCeti.Probability.backwardKernel_apply`: Bayes' formula for the Lebesgue density of
  `backwardKernel`.
* `TauCeti.Probability.isMarkovKernel_backwardKernel` and
  `TauCeti.Probability.compProd_backwardKernel_eq_map_swap`: the backward kernel is a Markov kernel
  reversing the two-time law.
* `TauCeti.Probability.integral_id_backwardKernel` and
  `TauCeti.Probability.integral_rankOne_sub_backwardKernel`: the mean and covariance of the
  backward kernel in terms of the score at the second level.
* `TauCeti.Probability.backwardKernel_eq_tilted`: the backward kernel is a Gaussian tilted by the
  log-density of the first-level law.
* `TauCeti.Probability.lintegral_lintegral_enorm_sub_smul_sq_backwardKernel`: the averaged second
  moment of the backward kernel about the rescaled observation.

## References

* J. Ho, A. Jain and P. Abbeel, *Denoising diffusion probabilistic models*, NeurIPS 2020,
  equation (11).
* Y. Song, J. Sohl-Dickstein, D. P. Kingma, A. Kumar, S. Ermon and B. Poole, *Score-based
  generative modeling through stochastic differential equations*, ICLR 2021.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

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
  have hf : μ₀.bind (gaussianKernel c₁ (s₁ ^ 2)) ≪ volume := by
    have hcomp := Measure.AbsolutelyContinuous.comp_left μ₀
      (κ := gaussianKernel c₁ (s₁ ^ 2)) (η := Kernel.const _ volume) (.of_forall fun x ↦ by
        rw [Kernel.const_apply, gaussianKernel_apply]
        exact multivariateGaussian_absolutelyContinuous
          (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hs₁)) _)
    have hconst : (Kernel.const (EuclideanSpace ℝ ι) volume :
        EuclideanSpace ℝ ι → Measure (EuclideanSpace ℝ ι)) = fun _ ↦ volume :=
      funext (Kernel.const_apply _)
    rw [hconst, Measure.bind_const] at hcomp
    exact hcomp.trans Measure.smul_absolutelyContinuous
  rw [twoTimeLaw, Measure.volume_eq_prod, ← Measure.compProd_const]
  refine hf.compProd (.of_forall fun x ↦ ?_)
  rw [Kernel.const_apply, gaussianKernel_apply]
  exact multivariateGaussian_absolutelyContinuous (Matrix.PosDef.one.smul (sub_pos.2 hv)) _

/-- For a nonzero finite data measure, Lebesgue measure is absolutely continuous with respect to the
two-time law when the first noise level is nonzero and the transition variance is positive. -/
theorem volume_absolutelyContinuous_twoTimeLaw {μ₀ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ₀] [NeZero μ₀] {c₁ s₁ c₂ s₂ : ℝ} (hs₁ : s₁ ≠ 0)
    (hv : (c₂ / c₁) ^ 2 * s₁ ^ 2 < s₂ ^ 2) :
    (volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) ≪
      twoTimeLaw μ₀ c₁ s₁ c₂ s₂ := by
  have hf : volume ≪ μ₀.bind (gaussianKernel c₁ (s₁ ^ 2)) := by
    rw [bind_gaussianKernel_eq_withDensity_smoothedDensity hs₁]
    exact withDensity_absolutelyContinuous' (by fun_prop)
      (.of_forall fun x ↦ ENNReal.ofReal_ne_zero_iff.2 (smoothedDensity_pos hs₁ x))
  rw [twoTimeLaw, Measure.volume_eq_prod, ← Measure.compProd_const]
  refine hf.compProd (.of_forall fun x ↦ ?_)
  rw [Kernel.const_apply, gaussianKernel_apply]
  exact multivariateGaussian_absolutelyContinuous' (Matrix.PosDef.one.smul (sub_pos.2 hv)) _

/-- A product `f z.1 * g z.2` of a continuous compactly supported `f` and a Lebesgue
a.e.-strongly measurable, essentially bounded `g` is integrable against the two-time law when the
first noise level is nonzero and the transition variance is positive. This discharges the
integrability hypothesis of `TauCeti.Probability.integral_mul_twoTimeLaw`. -/
theorem integrable_mul_twoTimeLaw_of_ae_norm_le
    {μ₀ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ₀]
    {c₁ s₁ c₂ s₂ M : ℝ} (hs₁ : s₁ ≠ 0) (hv : (c₂ / c₁) ^ 2 * s₁ ^ 2 < s₂ ^ 2)
    {f g : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : AEStronglyMeasurable g volume) (hM : ∀ᵐ y, ‖g y‖ ≤ M) :
    Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ f z.1 * g z.2)
      (twoTimeLaw μ₀ c₁ s₁ c₂ s₂) := by
  have hac := twoTimeLaw_absolutelyContinuous_volume (μ₀ := μ₀) hs₁ hv
  have hg' : AEStronglyMeasurable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ g z.2)
      (twoTimeLaw μ₀ c₁ s₁ c₂ s₂) :=
    (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mono_ac hac
  have hMg : ∀ᵐ z ∂(twoTimeLaw μ₀ c₁ s₁ c₂ s₂), ‖g z.2‖ ≤ M :=
    hac (Measure.quasiMeasurePreserving_snd.ae hM)
  obtain ⟨Mf, hMf⟩ := hfc.exists_bound_of_continuous hf
  refine Integrable.mono' (integrable_const (max Mf 0 * max M 0))
    ((hf.comp continuous_fst).aestronglyMeasurable.mul hg') (hMg.mono fun z hz ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((hMf z.1).trans (le_max_left _ _))
    (hz.trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)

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

/-- In positive dimension, the backward kernel vanishes whenever the transition variance
`s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2` is nonpositive. -/
@[simp]
theorem backwardKernel_eq_zero_of_le {μ₀ : Measure (EuclideanSpace ℝ ι)}
    [SFinite μ₀] [Nonempty ι] {c₁ s₁ c₂ s₂ : ℝ} (hv : s₂ ^ 2 ≤ (c₂ / c₁) ^ 2 * s₁ ^ 2)
    (y : EuclideanSpace ℝ ι) : backwardKernel μ₀ c₁ s₁ c₂ s₂ y = 0 := by
  rw [backwardKernel_def, gaussianPosterior_apply, gaussianPosteriorMeasure_eq_withDensity,
    Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 hv), zero_pow two_ne_zero, zero_smul]
  simp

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
  set v := s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2
  by_cases hzero : (c₂ / c₁) ^ 2 * s₁ ^ 2 = s₂ ^ 2 ∧ Nonempty ι
  · rcases hzero with ⟨hv', _⟩
    have hv0 : v = 0 := sub_eq_zero.2 hv'.symm
    rw [backwardKernel_eq_zero_of_le hv'.ge, hv0, zero_smul]
    simp
  · have hsd_eq : smoothedDensity (μ₀.bind (gaussianKernel c₁ (s₁ ^ 2))) (c₂ / c₁) √v y =
        smoothedDensity μ₀ c₂ s₂ y := by
      rcases lt_or_eq_of_le hv with hv' | hv'
      · exact congrFun (smoothedDensity_bind_gaussianKernel hc₁ hv') y
      · have : IsEmpty ι := not_nonempty_iff.1 fun hι ↦ hzero ⟨hv', hι⟩
        simp only [smoothedDensity_of_isEmpty, Measure.real, Measure.comp_apply_univ]
    rw [backwardKernel_def, gaussianPosterior_apply, gaussianPosteriorMeasure_eq_withDensity,
      Real.sq_sqrt (sub_nonneg.2 hv), hsd_eq,
      bind_gaussianKernel_eq_withDensity_smoothedDensity hs₁,
      ← withDensity_mul volume (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    dsimp only [Pi.mul_apply]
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
    · simp [hv.ge]
    · have : IsEmpty ι := not_nonempty_iff.1 hι
      simp [sub_eq_zero.2 (Subsingleton.elim _ _)]

/-- The Gaussian likelihood `φ_v(y - m • x)`, as a function of `x`, is a constant multiple of the
density of `N(m⁻¹ • y, (v / m ^ 2) • 1)`. -/
private theorem multivariateGaussianPDFReal_sub_smul {m v : ℝ} (hm : m ≠ 0) (hv : 0 < v)
    (y x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal 0 (v • 1) (y - m • x) =
      ((v / m ^ 2) ^ Fintype.card ι / v ^ Fintype.card ι) ^ ((1 : ℝ) / 2) *
        multivariateGaussianPDFReal (m⁻¹ • y) ((v / m ^ 2) • 1) x := by
  have hL (z : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin z = z := by simp
  rw [multivariateGaussianPDFReal_smul, multivariateGaussianPDFReal_smul]
  simp only [Matrix.det_one, mul_one, inv_one, hL, sub_zero, real_inner_self_eq_norm_sq]
  have hnorm : ‖y - m • x‖ ^ 2 = m ^ 2 * ‖x - m⁻¹ • y‖ ^ 2 := by
    rw [show y - m • x = (-m) • (x - m⁻¹ • y) by
      rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hm]; module]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]
  have hexp : v⁻¹ * (m ^ 2 * ‖x - m⁻¹ • y‖ ^ 2) = (v / m ^ 2)⁻¹ * ‖x - m⁻¹ • y‖ ^ 2 := by
    field_simp
  have hconst : ((v / m ^ 2) ^ Fintype.card ι / v ^ Fintype.card ι) ^ ((1 : ℝ) / 2) *
      ((v / m ^ 2) ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) =
        (v ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) := by
    rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv, mul_comm,
      ← mul_assoc, ← Real.rpow_add (by positivity)]
    norm_num
    rw [Real.rpow_neg (by positivity)]
  rw [hnorm, hexp, ← hconst]
  ring

/-- **The backward kernel is a tilted Gaussian.** For `c₁ ≠ 0`, `c₂ ≠ 0`, `s₁ ≠ 0` and positive
transition variance `v = s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2`, the backward kernel at `y` is the
Gaussian law `N((c₂ / c₁)⁻¹ • y, (v / (c₂ / c₁) ^ 2) • 1)` tilted by the logarithm of the
smoothed density `p₁ = smoothedDensity μ₀ c₁ s₁` at the first level, that is, the law with
density proportional to `p₁` against that Gaussian. -/
theorem backwardKernel_eq_tilted {μ₀ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ₀] [NeZero μ₀] {c₁ s₁ c₂ s₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hs₁ : s₁ ≠ 0) (hv : (c₂ / c₁) ^ 2 * s₁ ^ 2 < s₂ ^ 2) (y : EuclideanSpace ℝ ι) :
    backwardKernel μ₀ c₁ s₁ c₂ s₂ y =
      (multivariateGaussian ((c₂ / c₁)⁻¹ • y)
        (((s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) / (c₂ / c₁) ^ 2) • 1)).tilted
        fun x ↦ Real.log (smoothedDensity μ₀ c₁ s₁ x) := by
  have hvpos : 0 < s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2 := sub_pos.2 hv
  have hw : 0 < (s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) / (c₂ / c₁) ^ 2 := by positivity
  -- Bayes' formula, with the Gaussian likelihood rewritten as a Gaussian density in `x`.
  obtain ⟨K, hB⟩ : ∃ K : ℝ, backwardKernel μ₀ c₁ s₁ c₂ s₂ y =
      (multivariateGaussian ((c₂ / c₁)⁻¹ • y)
        (((s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) / (c₂ / c₁) ^ 2) • 1)).withDensity fun x ↦
          ENNReal.ofReal (K * Real.exp (Real.log (smoothedDensity μ₀ c₁ s₁ x))) := by
    refine ⟨(((s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) / (c₂ / c₁) ^ 2) ^ Fintype.card ι /
      (s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) ^ Fintype.card ι) ^ ((1 : ℝ) / 2) /
        smoothedDensity μ₀ c₂ s₂ y, ?_⟩
    rw [backwardKernel_apply hc₁ hs₁ hv.le, multivariateGaussian_eq_withDensity
      (Matrix.PosDef.one.smul hw), ← withDensity_mul _ (by fun_prop) (by fun_prop)]
    refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
    simp only [Pi.mul_apply, multivariateGaussianPDF_def]
    rw [← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _),
      Real.exp_log (smoothedDensity_pos hs₁ x),
      multivariateGaussianPDFReal_sub_smul (div_ne_zero hc₂ hc₁) hvpos]
    congr 1
    ring
  -- A probability measure with density `K * exp f` is the tilt by `f`.
  have : IsProbabilityMeasure ((multivariateGaussian ((c₂ / c₁)⁻¹ • y)
      (((s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) / (c₂ / c₁) ^ 2) • 1)).withDensity fun x ↦
        ENNReal.ofReal (K * Real.exp (Real.log (smoothedDensity μ₀ c₁ s₁ x)))) := by
    rw [← hB]
    exact (isMarkovKernel_backwardKernel hv).isProbabilityMeasure y
  rw [hB, Measure.tilted_eq_withDensity_of_isProbabilityMeasure (c := K) (by fun_prop)]

/-- **Averaged second moment of the backward kernel.** For `c₁ ≠ 0`, `c₂ ≠ 0` and positive
transition variance `v = s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2`, the mean squared distance of the
backward kernel at `y` to `(c₂ / c₁)⁻¹ • y`, averaged over the second-level law, is
`d v / (c₂ / c₁) ^ 2` times the mass of `μ₀`, where `d` is the dimension. -/
theorem lintegral_lintegral_enorm_sub_smul_sq_backwardKernel
    {μ₀ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ₀] {c₁ s₁ c₂ s₂ : ℝ} (hc₁ : c₁ ≠ 0)
    (hc₂ : c₂ ≠ 0) (hv : (c₂ / c₁) ^ 2 * s₁ ^ 2 < s₂ ^ 2) :
    ∫⁻ y, ∫⁻ x, ‖x - (c₂ / c₁)⁻¹ • y‖ₑ ^ 2 ∂(backwardKernel μ₀ c₁ s₁ c₂ s₂ y)
        ∂(μ₀.bind (gaussianKernel c₂ (s₂ ^ 2))) =
      ENNReal.ofReal (Fintype.card ι * ((s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) / (c₂ / c₁) ^ 2)) *
        μ₀ Set.univ := by
  rcases eq_zero_or_neZero μ₀ with rfl | _
  · simp
  have := isMarkovKernel_backwardKernel (μ₀ := μ₀) (s₁ := s₁) hv
  have hm : c₂ / c₁ ≠ 0 := div_ne_zero hc₂ hc₁
  have hv₀ : 0 ≤ s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2 := (sub_pos.2 hv).le
  -- Under the transition kernel, `x - (c₂ / c₁)⁻¹ • y` is `-(c₂ / c₁)⁻¹` times the noise.
  have hinner (x : EuclideanSpace ℝ ι) :
      ∫⁻ y, ‖x - (c₂ / c₁)⁻¹ • y‖ₑ ^ 2
          ∂(gaussianKernel (c₂ / c₁) (s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) x) =
        ENNReal.ofReal (Fintype.card ι * ((s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) / (c₂ / c₁) ^ 2)) := by
    rw [gaussianKernel_apply, ← Real.sq_sqrt hv₀,
      EuclideanSpace.multivariateGaussian_sq_smul_one_eq_map_stdGaussian,
      lintegral_map (by fun_prop) (by fun_prop)]
    generalize √(s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) = σ
    have hz (z : EuclideanSpace ℝ ι) : ‖x - (c₂ / c₁)⁻¹ • ((c₂ / c₁) • x + σ • z)‖ₑ ^ 2 =
        ENNReal.ofReal ((σ / (c₂ / c₁)) ^ 2) * ‖z‖ₑ ^ 2 := by
      rw [smul_add, inv_smul_smul₀ hm, sub_add_cancel_left, smul_smul, eNorm_neg, eNorm_smul,
        mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs,
        inv_mul_eq_div]
    simp_rw [hz]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_enorm_sq_stdGaussian,
      finrank_euclideanSpace, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      div_pow, mul_comm]
  rw [← Measure.lintegral_compProd (f := fun p ↦ ‖p.2 - (c₂ / c₁)⁻¹ • p.1‖ₑ ^ 2) (by fun_prop),
    compProd_backwardKernel_eq_map_swap hc₁ hv, lintegral_map (by fun_prop) measurable_swap,
    twoTimeLaw_def, Measure.lintegral_compProd (by fun_prop)]
  simp only [Prod.fst_swap, Prod.snd_swap, hinner, lintegral_const, Measure.comp_apply_univ]

end TauCeti.Probability
