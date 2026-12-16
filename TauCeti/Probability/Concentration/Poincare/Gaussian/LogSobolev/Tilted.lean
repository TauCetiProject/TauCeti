/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate
import TauCeti.Probability.Concentration.Poincare.RelativeEntropy
import TauCeti.Probability.Distributions.Gaussian.Isotropic

/-!
# A Gaussian law tilted by a function with Lipschitz gradient

Let `ν` be the isotropic Gaussian law `N(a, v I)`, `v > 0`, exponentially tilted by `f` (so `ν`
has density proportional to `exp f` with respect to `N(a, v I)`), where `f` is differentiable with
an `L`-Lipschitz gradient and `exp ∘ f` is integrable under `N(a, v I)`. Let `b = ∫ y dν` be the
Bochner integral of the identity, which is the mean of `ν` when `ν` has a first moment (and is `0`
otherwise). Then `ν` is close to the isotropic Gaussian law centred at `b` with the same
covariance:

`KL(ν ‖ N(b, v I)) ≤ (v L² / 2) ∫ ‖y - b‖² dν`.

No concavity of `f` and no bound on `v L` is assumed. Such laws arise as the exact reverse steps of
a denoising diffusion model, which are Gaussian laws tilted by the logarithm of a noised data
density.

The proof moves the centre of the reference. Write `g = ∇f(b)` and `c = a + v g`. Tilting by the
linear part `⟪g, ·⟫` of `f` moves the centre of `N(a, v I)` to `c`
(`TauCeti.Probability.multivariateGaussian_smul_one_tilted_add_inner`), so `ν` is `N(c, v I)`
tilted by `F = f - ⟪g, ·⟫`, whose gradient `∇f - g` vanishes at `b`. The Gaussian logarithmic
Sobolev inequality for `N(c, v I)` with constant `v`
(`TauCeti.Probability.logSobolevInequality_multivariateGaussian_smul_one`), in its form for tilts
(`MeasureTheory.Measure.LogSobolevInequality.klDiv_tilted_le`), gives
`KL(ν ‖ N(c, v I)) ≤ (v / 2) ∫ ‖∇f(y) - ∇f(b)‖² dν ≤ (v L² / 2) ∫ ‖y - b‖² dν`. Finally,
when `ν` has a first moment, moving the centre of the reference from `c` to the mean `b` of `ν`
only lowers the divergence (`TauCeti.klDiv_multivariateGaussian_eq_add`). When `ν` has no first
moment, the right side is infinite unless `L = 0`, and for `L = 0` the divergence from
`N(c, v I)` vanishes, so `ν` is that Gaussian law after all.

## Main results

* `TauCeti.Probability.klDiv_tilted_multivariateGaussian_add_smul_gradient_le`: for every point
  `p`, `KL(ν ‖ N(a + v ∇f(p), v I)) ≤ (v L² / 2) ∫ ‖y - p‖² dν`, with no moment assumption.
* `TauCeti.Probability.klDiv_tilted_multivariateGaussian_le`: the bound above.

## References

* L. Gross, *Logarithmic Sobolev inequalities*, Amer. J. Math. **97** (1975), 1061–1083.
* D. Bakry, I. Gentil, M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Grundlehren **348**, Springer, 2014, Chapter 5.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal Gradient RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Comparison with a Gaussian centred by the gradient at a point.** Let `v > 0`, let `f` be
differentiable with `L`-Lipschitz gradient, and let `exp ∘ f` be integrable under `N(a, v I)`.
For every point `p`, the tilt `ν` of `N(a, v I)` by `f`, with density proportional to `exp f`,
satisfies `KL(ν ‖ N(a + v ∇f(p), v I)) ≤ (v L² / 2) ∫ ‖y - p‖² dν`. No moment of `ν` is
assumed. -/
theorem klDiv_tilted_multivariateGaussian_add_smul_gradient_le {v : ℝ} (hv : 0 < v)
    (a : EuclideanSpace ℝ ι) {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f) {L : ℝ≥0}
    (hL : LipschitzWith L (∇ f))
    (hexp : Integrable (fun y ↦ exp (f y)) (multivariateGaussian a (v • 1)))
    (p : EuclideanSpace ℝ ι) :
    klDiv ((multivariateGaussian a (v • 1)).tilted f)
        (multivariateGaussian (a + v • ∇ f p) (v • 1)) ≤
      ENNReal.ofReal (v * L ^ 2 / 2) *
        ∫⁻ y, ‖y - p‖ₑ ^ 2 ∂(multivariateGaussian a (v • 1)).tilted f := by
  set g := ∇ f p
  set F : EuclideanSpace ℝ ι → ℝ := fun y ↦ f y - ⟪g, y⟫
  -- The tilt of `N(a, v I)` by `f` is the tilt of `N(a + v g, v I)` by `F`.
  have hνF : (multivariateGaussian a (v • 1)).tilted f =
      (multivariateGaussian (a + v • g) (v • 1)).tilted F := by
    rw [← multivariateGaussian_smul_one_tilted_add_inner hv a g F]
    simp only [F, sub_add_cancel]
  have hFexp : Integrable (fun y ↦ exp (F y)) (multivariateGaussian (a + v • g) (v • 1)) := by
    by_contra h
    have : IsProbabilityMeasure ((multivariateGaussian a (v • 1)).tilted f) :=
      isProbabilityMeasure_tilted hexp
    exact IsProbabilityMeasure.ne_zero _ (hνF.trans (tilted_of_not_integrable h))
  have hf1 : ContDiff ℝ 1 f := contDiff_one_iff_fderiv.2 ⟨hf, by
    simpa only [Function.comp_def, toDual_gradient] using
      (InnerProductSpace.toDual ℝ _).continuous.comp hL.continuous⟩
  have hgradF (y : EuclideanSpace ℝ ι) : ∇ F y = ∇ f y - g := by
    rw [← gradient_inner_const_left (𝕜 := ℝ) g y]
    exact gradient_sub (hf y) (hasGradientAt_inner_const_left g y).differentiableAt
  calc _ ≤ ENNReal.ofReal (v / 2) *
        ∫⁻ y, ‖∇ F y‖ₑ ^ 2 ∂(multivariateGaussian a (v • 1)).tilted f := by
        rw [hνF]
        exact (logSobolevInequality_multivariateGaussian_smul_one _ hv.le).klDiv_tilted_le
          (hf1.sub (ContDiff.inner ℝ contDiff_const contDiff_id)) hFexp
    _ ≤ ENNReal.ofReal (v / 2) *
        ∫⁻ y, ((L : ℝ≥0∞) * ‖y - p‖ₑ) ^ 2 ∂(multivariateGaussian a (v • 1)).tilted f := by
        gcongr with y
        rw [hgradF, ← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub]
        exact hL.edist_le_mul y p
    _ = _ := by
        simp_rw [mul_pow]
        rw [lintegral_const_mul' _ _ (by simp), ← mul_assoc, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_pow NNReal.zero_le_coe, ← ENNReal.ofReal_mul (by positivity)]
        ring_nf

/-- **A Gaussian law tilted by a function with Lipschitz gradient.** Let `v > 0`, let `f` be
differentiable with `L`-Lipschitz gradient, and let `exp ∘ f` be integrable under `N(a, v I)`.
The tilt `ν` of `N(a, v I)` by `f`, with density proportional to `exp f`, satisfies
`KL(ν ‖ N(b, v I)) ≤ (v L² / 2) ∫ ‖y - b‖² dν`, where `b = ∫ y dν` is the Bochner integral of the
identity. When `ν` has a first moment, `b` is its mean; otherwise the integral defaults to `0` and
the right side is infinite unless `L = 0`. -/
theorem klDiv_tilted_multivariateGaussian_le {v : ℝ} (hv : 0 < v) (a : EuclideanSpace ℝ ι)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f) {L : ℝ≥0} (hL : LipschitzWith L (∇ f))
    (hexp : Integrable (fun y ↦ exp (f y)) (multivariateGaussian a (v • 1))) :
    klDiv ((multivariateGaussian a (v • 1)).tilted f)
        (multivariateGaussian (∫ y, y ∂(multivariateGaussian a (v • 1)).tilted f) (v • 1)) ≤
      ENNReal.ofReal (v * L ^ 2 / 2) *
        ∫⁻ y, ‖y - ∫ z, z ∂(multivariateGaussian a (v • 1)).tilted f‖ₑ ^ 2
          ∂(multivariateGaussian a (v • 1)).tilted f := by
  set ν := (multivariateGaussian a (v • 1)).tilted f
  set b := ∫ y, y ∂ν
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hexp
  have hc := klDiv_tilted_multivariateGaussian_add_smul_gradient_le hv a hf hL hexp b
  by_cases hint : Integrable id ν
  · -- With a first moment, `b` is the mean of `ν`, and moving the centre of the reference there
    -- lowers the divergence.
    rw [klDiv_multivariateGaussian_eq_add ν hint _ hv] at hc
    exact le_self_add.trans hc
  -- Without a first moment, `∫ ‖y - b‖² dν` is infinite, and `L ≠ 0`, since for `L = 0` the
  -- divergence from `N(a + v ∇f(b), v I)` vanishes and `ν` is that Gaussian law.
  have hX : ∫⁻ y, ‖y - b‖ₑ ^ 2 ∂ν = ∞ := by
    by_contra hX
    have h2 : MemLp (fun y ↦ y - b) 2 ν := (continuous_id.sub continuous_const)
      |>.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.2 (lt_top_iff_ne_top.2 hX)
    refine hint (((h2.integrable one_le_two).add (integrable_const b)).congr
      (.of_forall fun y ↦ ?_))
    simp
  have hL0 : L ≠ 0 := by
    rintro rfl
    have h0 : klDiv ν (multivariateGaussian (a + v • ∇ f b) (v • 1)) = 0 :=
      le_antisymm (by simpa using hc) zero_le
    rw [klDiv_eq_zero_iff] at h0
    exact hint (h0 ▸ IsGaussian.integrable_id)
  rw [hX, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
  exact le_top

end TauCeti.Probability
