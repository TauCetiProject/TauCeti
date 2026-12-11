/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Analysis.Convex.Cocoercive
import TauCeti.Probability.Kernel.Randomization

/-!
# The unadjusted Langevin kernel

For a drift field `g : E → E` on a finite-dimensional real inner product space and a step size
`h : ℝ`, the *unadjusted Langevin algorithm* is the recursion

`x' = x - h • g x + √(2 h) • ξ`,

with `ξ` a standard Gaussian vector independent of `x`. For a measurable drift `g`, its Markov
kernel is `TauCeti.ulaKernel`; for a non-measurable `g` and `h ≠ 0` the definition is the zero
kernel, as is any `Kernel.map` along a non-measurable map.
When `g` is the gradient of a potential `U`, this is the Euler–Maruyama discretization of the
Langevin diffusion `dX = -∇U(X) dt + √2 dB`, and it is used to sample approximately from the
measure with density `exp (-U)`; nothing here assumes that `g` is a gradient unless a statement
says so.

From `x`, the kernel is the law of `x - h • g x + √(2 h) • ξ` (`TauCeti.ulaKernel_apply`); the
law after one step from `μ` is the convolution of the image of `μ` under the gradient step
`x ↦ x - h • g x` with the law of `√(2 h) • ξ` (`TauCeti.ulaKernel_comp`). Since convolution with
a common probability law does not increase a Wasserstein distance, one step of the kernel
multiplies it by at most any Lipschitz constant of the gradient step
(`TauCeti.wassersteinEDist_ulaKernel_le_mul`). If `g` is the gradient of an `m`-strongly convex
`U` and is `L`-Lipschitz, with `0 ≤ h` and `h * (m + L) ≤ 2`, the gradient step is
`(1 - h * m)`-Lipschitz, which gives

`W_p (ulaKernel g h ∘ₘ μ, ulaKernel g h ∘ₘ ν) ≤ (1 - h * m) * W_p (μ, ν)`

for all probability measures `μ`, `ν` and every exponent `p`
(`TauCeti.wassersteinEDist_ulaKernel_le`); this is a contraction when `0 < h * m`. No moment is
assumed, and `m` may be zero or negative, in which case the factor is at least `1`.

For `h ≤ 0` the noise coefficient `√(2 h)` is `0`, so for a measurable drift `g` the kernel is
deterministic; for `h = 0` it is the identity kernel whatever `g` is
(`TauCeti.ulaKernel_zero_right`).

## Main definitions

* `TauCeti.ulaKernel g h`: the kernel of one step of the unadjusted Langevin algorithm.

## Main results

* `TauCeti.ulaKernel_apply`, `TauCeti.isMarkovKernel_ulaKernel`: the law from a point, and the
  Markov property, for a measurable drift.
* `TauCeti.ulaKernel_comp`: the law after one step is a convolution.
* `TauCeti.wassersteinEDist_ulaKernel_le_mul`: one step is Lipschitz for every Wasserstein
  distance, with the Lipschitz constant of the gradient step.
* `TauCeti.wassersteinEDist_ulaKernel_le`: the Lipschitz bound `1 - h * m` for an `m`-strongly
  convex potential with `L`-Lipschitz gradient, a contraction when `0 < h * m`.

## References

* A. S. Dalalyan, *Further and stronger analogy between sampling and optimization: Langevin Monte
  Carlo and gradient descent*, COLT 2017, Lemma 1 and the proof of Theorem 1.
* A. Durmus and É. Moulines, *High-dimensional Bayesian inference via the unadjusted Langevin
  algorithm*, Bernoulli 25 (2019), Section 1 and Proposition 3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {g : E → E} {h : ℝ}

/-- The kernel of one step of the **unadjusted Langevin algorithm** with drift `g` and step `h`:
for a measurable `g`, from `x` it moves to `x - h • g x + √(2 h) • ξ`, with `ξ` drawn from the
standard Gaussian law (`TauCeti.ulaKernel_apply`), and it is a Markov kernel
(`TauCeti.isMarkovKernel_ulaKernel`). For a non-measurable `g` and `h ≠ 0` it is the zero kernel. -/
def ulaKernel (g : E → E) (h : ℝ) : Kernel E E :=
  (Kernel.id ×ₖ Kernel.const E (stdGaussian E)).map
    fun z ↦ z.1 - h • g z.1 + √(2 * h) • z.2

instance isSFiniteKernel_ulaKernel (g : E → E) (h : ℝ) : IsSFiniteKernel (ulaKernel g h) := by
  unfold ulaKernel
  infer_instance

/-- From `x`, the unadjusted Langevin kernel is the law of `x - h • g x + √(2 h) • ξ` for a
standard Gaussian `ξ`. -/
theorem ulaKernel_apply (hg : Measurable g) (h : ℝ) (x : E) :
    ulaKernel g h x = (stdGaussian E).map fun ξ ↦ x - h • g x + √(2 * h) • ξ :=
  Kernel.map_id_prod_const_apply (stdGaussian E) _ (by fun_prop) x

/-- For a measurable drift, the unadjusted Langevin kernel is a Markov kernel. -/
theorem isMarkovKernel_ulaKernel (hg : Measurable g) (h : ℝ) : IsMarkovKernel (ulaKernel g h) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

omit [BorelSpace E] in
/-- With step `0` the unadjusted Langevin kernel is the identity kernel, for every drift. -/
@[simp]
theorem ulaKernel_zero_right (g : E → E) : ulaKernel g 0 = Kernel.id := by
  have hfst : (fun z : E × E ↦ z.1 - (0 : ℝ) • g z.1 + √(2 * 0) • z.2) = Prod.fst := by
    funext z
    simp
  rw [ulaKernel, hfst, ← Kernel.fst_eq, Kernel.fst_prod]

/-- **The law after one step is a convolution.** For a measurable drift, the law after one step of
the unadjusted Langevin algorithm from `μ` is the image of `μ` under the gradient step
`x ↦ x - h • g x`, convolved with the law of `√(2 h) • ξ` for a standard Gaussian `ξ`. -/
theorem ulaKernel_comp (hg : Measurable g) (h : ℝ) (μ : Measure E) [SFinite μ] :
    ulaKernel g h ∘ₘ μ =
      μ.map (fun x ↦ x - h • g x) ∗ (stdGaussian E).map fun ξ ↦ √(2 * h) • ξ := by
  rw [ulaKernel, ← Measure.map_comp _ _ (by fun_prop), ← Measure.compProd_eq_comp_prod,
    Measure.compProd_const, Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), Function.comp_def]
  simp only [Prod.map_fst, Prod.map_snd]

/-- The Wasserstein bound of `TauCeti.wassersteinEDist_ulaKernel_le_mul`, for a measurable
drift. -/
private theorem wassersteinEDist_ulaKernel_le_mul_of_measurable (hg : Measurable g) {K : ℝ≥0}
    (hK : LipschitzWith K fun x ↦ x - h • g x) (p : ℝ≥0∞) (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinEDist p (ulaKernel g h ∘ₘ μ) (ulaKernel g h ∘ₘ ν) ≤
      K * wassersteinEDist p μ ν := by
  have hd : Measurable fun z : E × E ↦ edist z.1 z.2 := by fun_prop
  rw [ulaKernel_comp hg, ulaKernel_comp hg]
  exact (wassersteinEDist_conv_right_le hd _ _ _).trans
    (wassersteinEDist_map_le_mul hd (by fun_prop) hK μ ν)

/-- **One step is Lipschitz for every Wasserstein distance.** If the gradient step
`x ↦ x - h • g x` is `K`-Lipschitz, one step of the unadjusted Langevin algorithm multiplies the
`p`-Wasserstein distance between two probability measures by at most `K`. -/
theorem wassersteinEDist_ulaKernel_le_mul {K : ℝ≥0} (hK : LipschitzWith K fun x ↦ x - h • g x)
    (p : ℝ≥0∞) (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinEDist p (ulaKernel g h ∘ₘ μ) (ulaKernel g h ∘ₘ ν) ≤
      K * wassersteinEDist p μ ν := by
  rcases eq_or_ne h 0 with rfl | h0
  · -- With step `0` the drift does not matter, so it may be replaced by `0`.
    rw [show ulaKernel g 0 = ulaKernel 0 0 by simp]
    exact wassersteinEDist_ulaKernel_le_mul_of_measurable measurable_const (by simpa using hK) p μ ν
  · -- Otherwise the drift is recovered from the continuous gradient step.
    have hg : g = fun x ↦ h⁻¹ • (x - (x - h • g x)) := by
      funext x
      rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ h0, one_smul]
    have hmeas : Measurable g := by
      rw [hg]
      exact measurable_const.smul (measurable_id.sub hK.continuous.measurable)
    exact wassersteinEDist_ulaKernel_le_mul_of_measurable hmeas hK p μ ν

/-- **Wasserstein bound for one step of the unadjusted Langevin algorithm.** Let `U` be
`m`-strongly convex with gradient `g`, let `g` be `L`-Lipschitz, and let `0 ≤ h` with
`h * (m + L) ≤ 2`. For probability measures `μ`, `ν` and every exponent `p`, one step of the
unadjusted Langevin algorithm with step `h` is `(1 - h * m)`-Lipschitz for the `p`-Wasserstein
distance, a contraction when `0 < h * m`. No moment is assumed, and `m` may be zero or negative,
in which case the factor is at least `1`. -/
theorem wassersteinEDist_ulaKernel_le {U : E → ℝ} {m : ℝ} {L : ℝ≥0}
    (hU : StrongConvexOn univ m U) (hUg : ∀ x, HasFDerivAt U (innerSL ℝ (g x)) x)
    (hg : LipschitzWith L g) (hh : 0 ≤ h) (hhmL : h * (m + L) ≤ 2) (p : ℝ≥0∞)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinEDist p (ulaKernel g h ∘ₘ μ) (ulaKernel g h ∘ₘ ν) ≤
      ENNReal.ofReal (1 - h * m) * wassersteinEDist p μ ν :=
  -- `ENNReal.ofReal r` is defined as the coercion of `r.toNNReal`, the Lipschitz constant here.
  wassersteinEDist_ulaKernel_le_mul (hU.lipschitzWith_sub_smul hUg hg hh hhmL) p μ ν

end TauCeti
