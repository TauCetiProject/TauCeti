/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Analysis.Convex.Cocoercive
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.Randomization
import TauCeti.Probability.Moments.Variance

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

From `x`, the kernel is the law of `x - h • g x + √(2 h) • ξ` (`TauCeti.ulaKernel_apply`); for
`0 < h` it has a Gaussian density (`TauCeti.ulaKernel_apply_eq_withDensity`). The law
after one step from `μ` is the convolution of the image of `μ` under the gradient step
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

Iterating this bound with the triangle inequality controls the chain after `k` steps. If
`m ≠ 0`, then for `1 ≤ p` and all probability measures `μ`, `ν`,

`W_p (ulaKernel g h ^ k ∘ₘ μ, ν) ≤ (1 - h * m) ^ k * W_p (μ, ν)`
`  + (1 - (1 - h * m) ^ k) / (h * m) * W_p (ulaKernel g h ∘ₘ ν, ν)`

(`TauCeti.wassersteinEDist_ulaKernel_pow_le`): the law of the chain approaches `ν` geometrically
up to the *one-step defect* `W_p (ulaKernel g h ∘ₘ ν, ν)` of `ν` divided by `h * m`. For an
invariant probability measure `π` the defect vanishes, which gives
`W_p (ulaKernel g h ^ k ∘ₘ μ, π) ≤ (1 - h * m) ^ k * W_p (μ, π)` with no condition on `m`
(`TauCeti.wassersteinEDist_ulaKernel_pow_le_of_invariant`): when `0 < h * m` and `W_p (μ, π) < ∞`,
the chain converges to `π` at the rate `(1 - h * m) ^ k`. Conversely, when
`0 < m` and `0 < h`, the distance from an invariant probability measure `π` to any probability
measure `ν` at finite distance from it is at most the one-step defect of `ν` divided by `h * m`
(`TauCeti.wassersteinEDist_le_of_invariant_ulaKernel`): the bias of the invariant law against,
say, the target measure is controlled by how far one step moves the target.

For `h ≤ 0` the noise coefficient `√(2 h)` is `0`, so for a measurable drift `g` the kernel is
deterministic; for `h = 0` it is the identity kernel whatever `g` is
(`TauCeti.ulaKernel_zero_right`).

## Main definitions

* `TauCeti.ulaKernel g h`: the kernel of one step of the unadjusted Langevin algorithm.
* `TauCeti.ulaDensity g h`: for `0 < h`, its transition density up to a constant factor.

## Main results

* `TauCeti.ulaKernel_apply`, `TauCeti.isMarkovKernel_ulaKernel`: the law from a point, and the
  Markov property, for a measurable drift.
* `TauCeti.ulaKernel_apply_eq_withDensity`: the density of the law from a point, for `0 < h`.
* `TauCeti.memLp_ulaKernel`, `TauCeti.integral_id_ulaKernel`,
  `TauCeti.integral_norm_sub_sq_ulaKernel`: the law from a point has finite moments of all orders,
  its mean is the gradient step, and its second moment about any point.
* `TauCeti.ulaKernel_comp`: the law after one step is a convolution.
* `TauCeti.wassersteinEDist_ulaKernel_le_mul`: one step is Lipschitz for every Wasserstein
  distance, with the Lipschitz constant of the gradient step.
* `TauCeti.wassersteinEDist_ulaKernel_le`: the Lipschitz bound `1 - h * m` for an `m`-strongly
  convex potential with `L`-Lipschitz gradient, a contraction when `0 < h * m`.
* `TauCeti.wassersteinEDist_ulaKernel_apply_le`: the same bound for the steps from two points.
* `TauCeti.wassersteinEDist_ulaKernel_pow_le`: the distance after `k` steps to any probability
  measure, in terms of the initial distance and the one-step defect.
* `TauCeti.wassersteinEDist_ulaKernel_pow_le_of_invariant`: the distance after `k` steps to an
  invariant probability measure is at most `(1 - h * m) ^ k` times the initial distance, which is
  geometric convergence when `0 < h * m` and the initial distance is finite.
* `TauCeti.wassersteinEDist_le_of_invariant_ulaKernel`: the distance from an invariant probability
  measure is at most the one-step defect divided by `h * m`.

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

/-- The unadjusted Langevin kernel is a Markov kernel or the zero kernel, for every drift. -/
instance isZeroOrMarkovKernel_ulaKernel (g : E → E) (h : ℝ) :
    IsZeroOrMarkovKernel (ulaKernel g h) := by
  unfold ulaKernel
  infer_instance

/-- From `x`, the unadjusted Langevin kernel is the law of `x - h • g x + √(2 h) • ξ` for a
standard Gaussian `ξ`. -/
theorem ulaKernel_apply (hg : Measurable g) (h : ℝ) (x : E) :
    ulaKernel g h x = (stdGaussian E).map fun ξ ↦ x - h • g x + √(2 * h) • ξ :=
  Kernel.map_id_prod_const_apply (stdGaussian E) _ (by fun_prop) x

/-- The Gaussian weight `exp (-‖y - x + h • g x‖² / (4 h))` of a move from `x` to `y` in one step
of the unadjusted Langevin algorithm. For `0 < h` it is the transition density up to a constant
factor (`TauCeti.ulaKernel_apply_eq_withDensity`). -/
def ulaDensity (g : E → E) (h : ℝ) (x y : E) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-‖y - x + h • g x‖ ^ 2 / (4 * h)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ulaDensity_def (g : E → E) (h : ℝ) (x y : E) :
    ulaDensity g h x y = ENNReal.ofReal (Real.exp (-‖y - x + h • g x‖ ^ 2 / (4 * h))) := (rfl)

/-- For a measurable drift the transition density is jointly measurable. -/
@[fun_prop]
theorem measurable_ulaDensity (hg : Measurable g) (h : ℝ) :
    Measurable (Function.uncurry (ulaDensity g h)) := by
  simp only [Function.uncurry_def, ulaDensity_def]
  fun_prop

/-- **The transition density of the unadjusted Langevin kernel.** For a measurable drift and a
positive step size, the law of one step from `x` has density
`y ↦ exp (-‖y - x + h • g x‖² / (4 h))` against `(4 π h) ^ (-d / 2)` times Lebesgue measure, where
`d` is the dimension of the space. -/
theorem ulaKernel_apply_eq_withDensity (hg : Measurable g) (hh : 0 < h) (x : E) :
    ulaKernel g h x =
      (ENNReal.ofReal ((4 * Real.pi * h) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
          (volume : Measure E)).withDensity (ulaDensity g h x) := by
  have hmap : (fun ξ : E ↦ x - h • g x + √(2 * h) • ξ) =
      (· + (x - h • g x)) ∘ (√(2 * h) • ·) := by
    ext ξ
    exact add_comm _ _
  rw [ulaKernel_apply hg, hmap, ← Measure.map_map (by fun_prop) (by fun_prop),
    Probability.map_smul_stdGaussian_eq_withDensity_norm E (by positivity),
    Measure.map_add_right_withDensity, withDensity_smul_measure,
    ← withDensity_smul _ (measurable_ulaDensity hg h).of_uncurry_left]
  congr 1
  ext y
  rw [Pi.smul_apply, smul_eq_mul, ulaDensity_def, ← ENNReal.ofReal_mul (by positivity),
    Real.sq_sqrt (by positivity), sub_add]
  ring_nf

/-- For a measurable drift, the unadjusted Langevin kernel is a Markov kernel. -/
theorem isMarkovKernel_ulaKernel (hg : Measurable g) (h : ℝ) : IsMarkovKernel (ulaKernel g h) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- **The mean of one step** is the gradient step `x - h • g x`. -/
theorem integral_id_ulaKernel (hg : Measurable g) (h : ℝ) (x : E) :
    ∫ y, y ∂ulaKernel g h x = x - h • g x := by
  rw [ulaKernel_apply hg, integral_map (by fun_prop) (by fun_prop),
    Probability.integral_add_smul_stdGaussian]

/-- **The second moment of one step.** About any point `c`, the law of one step from `x` has second
moment `‖x - h • g x - c‖ ^ 2 + 2 * h * d`, where `d` is the dimension. -/
theorem integral_norm_sub_sq_ulaKernel (hg : Measurable g) (hh : 0 ≤ h) (x c : E) :
    ∫ y, ‖y - c‖ ^ 2 ∂ulaKernel g h x =
      ‖x - h • g x - c‖ ^ 2 + 2 * h * Module.finrank ℝ E := by
  rw [ulaKernel_apply hg, integral_map (by fun_prop) (by fun_prop)]
  set a := x - h • g x - c
  have hid : MemLp id 2 (stdGaussian E) := IsGaussian.memLp_two_id
  have hf : MemLp (fun ξ ↦ a + √(2 * h) • ξ) 2 (stdGaussian E) :=
    (memLp_const a).add (hid.const_smul _)
  have h := hf.integral_norm_sub_integral_sq
  simp only [Probability.integral_add_smul_stdGaussian, add_sub_cancel_left, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, integral_const_mul, Real.sq_sqrt (mul_nonneg zero_le_two hh),
    TauCeti.Probability.integral_norm_sq_stdGaussian] at h
  simp only [add_sub_right_comm _ _ c]
  linarith

omit [BorelSpace E] in
/-- With step `0` the unadjusted Langevin kernel is the identity kernel, for every drift. -/
@[simp]
theorem ulaKernel_zero_right (g : E → E) : ulaKernel g 0 = Kernel.id := by
  have hfst : (fun z : E × E ↦ z.1 - (0 : ℝ) • g z.1 + √(2 * 0) • z.2) = Prod.fst := by
    funext z
    simp
  rw [ulaKernel, hfst, ← Kernel.fst_eq, Kernel.fst_prod]

/-- For a drift that is not measurable and a nonzero step size, the unadjusted Langevin kernel is
the zero kernel. -/
theorem ulaKernel_of_not_measurable (hg : ¬ Measurable g) (hh : h ≠ 0) : ulaKernel g h = 0 := by
  rw [ulaKernel]
  refine Kernel.map_of_not_measurable _ fun hmap ↦ hg ?_
  have h₁ : Measurable fun x ↦ x - h • g x := by
    simpa [Function.comp_def] using hmap.comp (measurable_id.prodMk (measurable_const (a := 0)))
  have h₂ : g = fun x ↦ h⁻¹ • (x - (x - h • g x)) := by
    ext x
    rw [sub_sub_cancel, inv_smul_smul₀ hh]
  rw [h₂]
  exact (measurable_id.sub h₁).const_smul _

/-- The law of one step of the unadjusted Langevin algorithm has finite moments of all orders, for
every drift and every step size. -/
theorem memLp_ulaKernel (g : E → E) (h : ℝ) (x : E) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp id p (ulaKernel g h x) := by
  by_cases hg : Measurable g
  · rw [ulaKernel_apply hg, memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
    exact (memLp_const _).add ((IsGaussian.memLp_id _ p hp).const_smul _)
  rcases eq_or_ne h 0 with rfl | hh
  · rw [ulaKernel_zero_right, Kernel.id_apply]
    exact (memLp_const x).ae_eq (ae_dirac_eq (a := x) ▸ rfl)
  · rw [ulaKernel_of_not_measurable hg hh, _root_.zero_apply]
    exact memLp_measure_zero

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

/-- One step from two points `x` and `y`: the Wasserstein distances of the laws, for every exponent,
are at most `(1 - h * m) * edist x y`. -/
theorem wassersteinEDist_ulaKernel_apply_le {U : E → ℝ} {m : ℝ} {L : ℝ≥0}
    (hU : StrongConvexOn univ m U)
    (hUg : ∀ x, HasFDerivAt U (innerSL ℝ (g x)) x) (hg : LipschitzWith L g) (hh : 0 ≤ h)
    (hhmL : h * (m + L) ≤ 2) (p : ℝ≥0∞) (x y : E) :
    wassersteinEDist p (ulaKernel g h x) (ulaKernel g h y) ≤
      ENNReal.ofReal (1 - h * m) * edist x y := by
  have h := wassersteinEDist_ulaKernel_le hU hUg hg hh hhmL p (.dirac x) (.dirac y)
  rw [Measure.dirac_bind (Kernel.measurable _), Measure.dirac_bind (Kernel.measurable _)] at h
  refine h.trans ?_
  gcongr
  exact (wassersteinEDist_mono_exponent le_top _ _).trans_eq
    (wassersteinEDist_dirac_dirac ENNReal.top_ne_zero x y)

omit [FiniteDimensional ℝ E] in
/-- The degenerate case of the bounds below: if the factor `1 - h * m` of
`TauCeti.wassersteinEDist_ulaKernel_le` is negative, the gradient step would have a negative
Lipschitz constant, so the space is trivial and any two probability measures on it are at
Wasserstein distance `0`. -/
private theorem wassersteinEDist_eq_zero_of_one_sub_mul_neg {U : E → ℝ} {m : ℝ} {L : ℝ≥0}
    (hU : StrongConvexOn univ m U) (hUg : ∀ x, HasFDerivAt U (innerSL ℝ (g x)) x)
    (hg : LipschitzWith L g) (hh : 0 ≤ h) (hhmL : h * (m + L) ≤ 2) (hρ : 1 - h * m < 0)
    (p : ℝ≥0∞) (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinEDist p μ ν = 0 := by
  have : Subsingleton E := ⟨fun x y ↦ sub_eq_zero.1 <| norm_le_zero_iff.1 <| by
    nlinarith [hU.norm_sub_smul_sub_le hUg hg hh hhmL x y,
      norm_nonneg ((x - h • g x) - (y - h • g y)), norm_nonneg (x - y)]⟩
  obtain rfl : μ = ν := by
    ext s hs
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [hne.eq_univ, measure_univ, measure_univ]
  exact wassersteinEDist_self p μ

/-- **Convergence up to the one-step defect.** Let `U` be `m`-strongly convex with gradient `g`,
let `g` be `L`-Lipschitz, and let `0 ≤ h` with `h * (m + L) ≤ 2` and `m ≠ 0`. For `1 ≤ p`, all
probability measures `μ`, `ν` and every `k`, the law after `k` steps of the unadjusted Langevin
algorithm from `μ` is within `(1 - h * m) ^ k * W_p (μ, ν)` of `ν`, up to
`(1 - (1 - h * m) ^ k) / (h * m)` times the one-step defect `W_p (ulaKernel g h ∘ₘ ν, ν)` of `ν`.
For `h ≠ 0` the second factor is the geometric sum `∑ i < k, (1 - h * m) ^ i`. -/
theorem wassersteinEDist_ulaKernel_pow_le {U : E → ℝ} {m : ℝ} {L : ℝ≥0}
    (hU : StrongConvexOn univ m U) (hUg : ∀ x, HasFDerivAt U (innerSL ℝ (g x)) x)
    (hg : LipschitzWith L g) (hm : m ≠ 0) (hh : 0 ≤ h) (hhmL : h * (m + L) ≤ 2) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (k : ℕ) (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinEDist p ((ulaKernel g h ^ k) ∘ₘ μ) ν ≤
      ENNReal.ofReal ((1 - h * m) ^ k) * wassersteinEDist p μ ν +
        ENNReal.ofReal ((1 - (1 - h * m) ^ k) / (h * m)) *
          wassersteinEDist p (ulaKernel g h ∘ₘ ν) ν := by
  rcases hh.eq_or_lt with rfl | hh'
  · -- With step `0` the kernel is the identity and both coefficients are trivial.
    rw [ulaKernel_zero_right, ← Kernel.one_def, one_pow, Kernel.one_def, Measure.id_comp]
    simp
  have := isMarkovKernel_ulaKernel hg.continuous.measurable h
  rcases lt_or_ge (1 - h * m) 0 with hρ | hρ
  · simp [wassersteinEDist_eq_zero_of_one_sub_mul_neg hU hUg hg hh hhmL hρ]
  have hd : Measurable fun z : E × E ↦ edist z.1 z.2 := by fun_prop
  have hhm : h * m ≠ 0 := mul_ne_zero hh'.ne' hm
  have hgeom : ∑ i ∈ Finset.range k, (1 - h * m) ^ i = (1 - (1 - h * m) ^ k) / (h * m) := by
    rw [geom_sum_eq (by simpa [sub_eq_self] using hhm)]
    field_simp
    ring
  have := Kernel.wassersteinEDist_pow_comp_le_add hd hp (ulaKernel g h)
    (fun μ ν _ _ ↦ wassersteinEDist_ulaKernel_le hU hUg hg hh hhmL p μ ν) k μ ν
  rw [ENNReal.ofReal_pow hρ, ← hgeom, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ pow_nonneg hρ i]
  simp_rw [ENNReal.ofReal_pow hρ]
  exact this

/-- **Convergence to an invariant law.** Let `U` be `m`-strongly convex with gradient `g`, let `g`
be `L`-Lipschitz, and let `0 ≤ h` with `h * (m + L) ≤ 2`. If the probability measure `π` is
invariant under the unadjusted Langevin kernel, then for `1 ≤ p`, every probability measure `μ`
and every `k`, the law after `k` steps from `μ` is within `(1 - h * m) ^ k * W_p (μ, π)` of `π`.
This is geometric convergence to `π` when `0 < h * m` and `W_p (μ, π) < ∞`; no sign condition on
`m` is needed for the bound itself. -/
theorem wassersteinEDist_ulaKernel_pow_le_of_invariant {U : E → ℝ} {m : ℝ} {L : ℝ≥0}
    (hU : StrongConvexOn univ m U) (hUg : ∀ x, HasFDerivAt U (innerSL ℝ (g x)) x)
    (hg : LipschitzWith L g) (hh : 0 ≤ h) (hhmL : h * (m + L) ≤ 2) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {π : Measure E} [IsProbabilityMeasure π] (hπ : (ulaKernel g h).Invariant π)
    (k : ℕ) (μ : Measure E) [IsProbabilityMeasure μ] :
    wassersteinEDist p ((ulaKernel g h ^ k) ∘ₘ μ) π ≤
      ENNReal.ofReal ((1 - h * m) ^ k) * wassersteinEDist p μ π := by
  have := isMarkovKernel_ulaKernel hg.continuous.measurable h
  rcases lt_or_ge (1 - h * m) 0 with hρ | hρ
  · simp [wassersteinEDist_eq_zero_of_one_sub_mul_neg hU hUg hg hh hhmL hρ]
  have hd : Measurable fun z : E × E ↦ edist z.1 z.2 := by fun_prop
  have := Kernel.wassersteinEDist_pow_comp_le_add hd hp (ulaKernel g h)
    (fun μ ν _ _ ↦ wassersteinEDist_ulaKernel_le hU hUg hg hh hhmL p μ ν) k μ π
  rwa [hπ.def, wassersteinEDist_self_of_measurable_edist hd, mul_zero, add_zero,
    ← ENNReal.ofReal_pow hρ] at this

/-- **The invariant law is controlled by the one-step defect.** Let `U` be `m`-strongly convex
with gradient `g`, let `g` be `L`-Lipschitz, and let `0 < m`, `0 < h` and `h * (m + L) ≤ 2`. If the
probability measure `π` is invariant under the unadjusted Langevin kernel and `ν` is a probability
measure at finite `p`-Wasserstein distance from `π`, with `1 ≤ p`, then
`W_p (π, ν) ≤ W_p (ulaKernel g h ∘ₘ ν, ν) / (h * m)`. The distance is finite for instance when `π`
and `ν` both have finite `p`-th moment
(`TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment`). -/
theorem wassersteinEDist_le_of_invariant_ulaKernel {U : E → ℝ} {m : ℝ} {L : ℝ≥0}
    (hU : StrongConvexOn univ m U) (hUg : ∀ x, HasFDerivAt U (innerSL ℝ (g x)) x)
    (hg : LipschitzWith L g) (hm : 0 < m) (hh : 0 < h) (hhmL : h * (m + L) ≤ 2) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {π : Measure E} [IsProbabilityMeasure π] (hπ : (ulaKernel g h).Invariant π)
    (ν : Measure E) [IsProbabilityMeasure ν] (hπν : wassersteinEDist p π ν ≠ ∞) :
    wassersteinEDist p π ν ≤
      ENNReal.ofReal (h * m)⁻¹ * wassersteinEDist p (ulaKernel g h ∘ₘ ν) ν := by
  have := isMarkovKernel_ulaKernel hg.continuous.measurable h
  rcases lt_or_ge (1 - h * m) 0 with hρ | hρ
  · simp [wassersteinEDist_eq_zero_of_one_sub_mul_neg hU hUg hg hh.le hhmL hρ]
  have hd : Measurable fun z : E × E ↦ edist z.1 z.2 := by fun_prop
  have hhm : 0 < h * m := mul_pos hh hm
  -- Here `1 - ofReal (1 - h * m) = ofReal (h * m)`, and multiplying by its inverse concludes.
  have key := hπ.one_sub_mul_wassersteinEDist_le hd hp
    (wassersteinEDist_ulaKernel_le hU hUg hg hh.le hhmL p π ν) hπν
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hρ, sub_sub_cancel] at key
  calc wassersteinEDist p π ν
      = ENNReal.ofReal (h * m)⁻¹ * (ENNReal.ofReal (h * m) * wassersteinEDist p π ν) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hhm.le), inv_mul_cancel₀ hhm.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by gcongr

end TauCeti
