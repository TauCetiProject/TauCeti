/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.CompMul
public import TauCeti.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Topology.Instances.RealVectorSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Dilation scaling of the lower Lebesgue integral

Dilating the variable of a function on a finite-dimensional real normed space `E` by a nonzero
scalar `r` rescales its integral against an additive Haar measure by `|(r ^ n)⁻¹|`, where `n` is
the dimension of `E`. Mathlib records this for the Bochner integral as
`MeasureTheory.Measure.integral_comp_smul`; this file is the lower-Lebesgue-integral counterpart,
proved the same way from `MeasureTheory.Measure.map_addHaar_smul`, and, like the Bochner version,
needing no measurability hypothesis. Unlike the Bochner version, it needs `r ≠ 0`: for `r = 0`
the left-hand side is `g 0 * μ univ`, which is `∞` in positive dimension unless `g 0 = 0`.

Dilating each coordinate of `ℝ^ι` by its own nonzero factor `cᵢ` rescales an additive Haar
measure by `|∏ᵢ cᵢ|⁻¹` (`MeasureTheory.Measure.map_mul_pi_addHaar_eq_smul`), by Mathlib's
`MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar` for the diagonal matrix of the
factors. The Bochner integral is rescaled by the same factor, for all factors
(`TauCeti.integral_comp_mul_pi`), by the linear change of variables
`MeasureTheory.Measure.integral_comp_linearMap` for the diagonal matrix.

For `ε > 0` the dilation `k_ε(y) = ε⁻ᵈ k(ε⁻¹ • y)` of a kernel `k`, where `d` is the dimension
of `E`, has the same integral as `k`. Substituting `y = ε • z` turns the average of a function `g`
against `k_ε` into the average of `z ↦ g (ε • z)` against `k`. When `g` is bounded and continuous
at `0`, these averages converge to `(∫ k) • g 0` as `ε → 0⁺` by dominated convergence, with no sign,
normalization or support condition on the real or complex kernel `k`. Applied to the translates of
an `Lᵖ` function, this gives the approximate-identity property of dilated kernels in
`TauCeti.MeasureTheory.Function.Lp.Convolution.Basic`. For an essentially bounded kernel
supported in
`ball 0 R`, continuity of `g` can be replaced by a Lebesgue point condition at `0` with a
prescribed value `v`: the averages differ from `(∫ k) • v` by at most `K μ(ball 0 R)` times the
mean oscillation `⨍_{ball 0 (ε R)} ‖g - v‖`. This gives the convergence of approximate identities
at Lebesgue points in `TauCeti.Analysis.Convolution.LebesguePoint`.

On the plane `ℝ × ℝ`, the Bochner case `MeasureTheory.Measure.setIntegral_comp_smul` of a set
integral is restated with its Jacobian computed: substituting `z = c • z'` contributes the factor
`c * c`. On the complex plane, the Bochner case `MeasureTheory.Measure.integral_comp_smul` is
restated likewise: pulling back by the real dilation `z ↦ t • z` divides the integral by `t²`.

Dilation in the first coordinate preserves the product integral after compensation by the
inverse Haar Jacobian. The parameter measure can be any s-finite measure for which the dilation
factor is positive almost everywhere. For Lebesgue measure on the positive half-line, pairing a
profile with the derivative of a test function along dilated rays gives the mass of the profile
times the negative of the test value at the origin.

## Main declarations

* `MeasureTheory.Measure.lintegral_comp_smul`:
  `∫⁻ x, g (r • x) ∂μ = |(r ^ n)⁻¹| * ∫⁻ x, g x ∂μ`.
* `MeasureTheory.Measure.lintegral_comp_inv_smul`: the same law written for `r⁻¹`, with factor
  `|r ^ n|`.
* `MeasureTheory.Measure.lintegral_comp_homothety`: the same law for the homothety of ratio `r`
  about any centre.
* `MeasureTheory.Measure.integral_comp_homothety`: the Bochner counterpart, for every ratio `r`.
* `MeasureTheory.Measure.integral_pow_finrank_smul_comp_add_smul_sub`: for `t > 0`, the
  substitution `w = x + t • (y - x)`, of Jacobian `t ^ n`, preserves the Bochner integral.
* `MeasureTheory.Measure.map_addHaar_const_add_smul`: the image of an additive Haar measure under
  the affine map `y ↦ c + r • y`, `r ≠ 0`, is the measure scaled by `|(r ^ n)⁻¹|`.
* `MeasureTheory.Measure.setLIntegral_comp_add_smul`: the `lintegral_comp_smul` law for the
  affine map `y ↦ c + r • y`, on the preimage of any set.
* `MeasureTheory.Measure.lintegral_comp_mul_add`: the `ℝ` specialization for `t ↦ a * t + b`,
  `a ≠ 0`, with factor `|a⁻¹|`.
* `MeasureTheory.Measure.setLIntegral_comp_sub_smul`: the same law for `y ↦ x - r • y`, on any
  set, and `MeasureTheory.Measure.setLIntegral_ball_comp_sub_smul`: over a ball `B(0, R)` it gives
  `μ (B(0, R))` times the average over `B(x, r R)`, for `r > 0`.
* `MeasureTheory.Measure.setIntegral_comp_add_smul`: the Bochner counterpart of
  `setLIntegral_comp_add_smul`, on any set and for every `r`, and
  `MeasureTheory.Measure.setIntegral_ball_comp_add_smul`: the substitution `y = c + R • ζ` from
  `B(0, r)` to `B(c, R r)`, for `R > 0`, with factor `(R ^ n)⁻¹`.
* `MeasureTheory.Measure.measure_eq_ofReal_mul_measure_preimage_sub_smul`: the corresponding
  scaling of the measure of a set under `z ↦ r⁻¹ • (x - z)`.
* `MeasureTheory.Measure.setIntegral_ball_comp_inv_smul_sub`: for `R > 0`, the Bochner integral
  over `B(c, R)` of `y ↦ g (R⁻¹ • (y - c))` is `Rⁿ` times the integral of `g` over the unit ball.
* `MeasureTheory.Measure.map_mul_pi_addHaar_eq_smul`: the image of an additive Haar measure on
  `ℝ^ι` under `x ↦ (cᵢ xᵢ)ᵢ` is the measure scaled by `|∏ᵢ cᵢ|⁻¹`.
* `TauCeti.integral_eq_smul_integral_add_mul`: `∫ y, F y = L • ∫ u, F (b + L * u)` on `ℝ` for
  `L > 0`.
* `TauCeti.integral_comp_mul_pi`: `∫ x, F (fun i ↦ cᵢ xᵢ) = |∏ᵢ cᵢ|⁻¹ • ∫ y, F y` on `ℝ^ι`.
* `TauCeti.integral_inv_pow_finrank_smul_comp_inv_smul`: for `ε > 0` the dilation `k_ε` has the
  same integral as `k`.
* `TauCeti.setIntegral_inv_pow_finrank_smul_comp_inv_smul`: the integral of `k_ε` over a set `s`
  is the integral of `k` over `ε⁻¹ • s`.
* `TauCeti.integral_comp_inv_smul_smul`: the average of a function against the dilation
  `k_ε(y) = ε⁻ᵈ k(ε⁻¹ • y)` of a kernel is the average of its rescaling `g (ε • ·)` against `k`.
* `MeasureTheory.Integrable.inv_pow_finrank_smul_comp_inv_smul`: the dilation `k_ε` of an
  integrable function is integrable for every real `ε`.
* `TauCeti.integral_norm_inv_pow_finrank_smul_comp_inv_smul`: for `ε ≠ 0` the dilation `k_ε` has
  the same `L¹` norm as `k`, and `TauCeti.integral_norm_inv_pow_finrank_smul_comp_inv_smul_le`
  bounds its `L¹` norm by that of `k` for every real `ε`.
* `TauCeti.lintegral_ofReal_abs_inv_pow_finrank_mul_comp_inv_smul`: for `ε ≠ 0`,
  `∫⁻ x, ENNReal.ofReal |(ε ^ finrank ℝ E)⁻¹| * g (ε⁻¹ • x) ∂μ = ∫⁻ x, g x ∂μ`, and
  `TauCeti.lintegral_ofReal_inv_pow_finrank_mul_comp_inv_smul` drops the absolute value for `ε > 0`.
* `MeasureTheory.AEStronglyMeasurable.inv_pow_finrank_smul_comp_inv_smul`: the dilation `k_ε` of
  an a.e. strongly measurable function is a.e. strongly measurable for every real `ε`.
* `TauCeti.lintegral_eNorm_inv_pow_finrank_smul_comp_inv_smul`: for `ε ≠ 0`, the dilation `k_ε`
  has the same `L¹` extended-norm integral `∫⁻ y, ‖k y‖ₑ ∂μ` as `k`, and
  `TauCeti.lintegral_eNorm_inv_pow_finrank_smul_comp_inv_smul_le` bounds it by that of `k` for
  every real `ε`.
* `TauCeti.ae_norm_inv_pow_finrank_smul_comp_inv_smul_le`: an a.e. norm bound `‖k y‖ ≤ M` scales
  to `‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)‖ ≤ |(ε ^ finrank ℝ E)⁻¹| * M` for every real `ε`.
* `TauCeti.tendsto_integral_comp_inv_smul_smul`: for an integrable real or complex kernel `k` and
  a bounded function `g` continuous at `0`, the averages of `g` against `k_ε` converge to
  `(∫ k) • g 0` as `ε → 0⁺`.
* `MeasureTheory.MemLp.tendsto_integral_comp_sub_smul_smul`: for an essentially bounded function
  `φ` continuous at `0` and an integrable function `f`, the integrals `∫ y, φ (z - s • y) • f y ∂μ`
  converge to `φ 0 • ∫ f` as `s → 0⁺` and `z → 0`.
* `TauCeti.norm_integral_comp_inv_smul_smul_sub_le`: for a kernel `k` bounded by `K` and supported
  in `ball 0 R`, the average of `g` against `k_ε` differs from `(∫ k) • v` by at most
  `K μ(ball 0 R) ⨍_{ball 0 (ε R)} ‖g - v‖`.
* `TauCeti.tendsto_integral_comp_inv_smul_smul_of_tendsto_average_norm_sub`: for an essentially
  bounded, compactly supported kernel `k` and a function `g` with Lebesgue value `v` at `0`, the
  averages of `g` against `k_ε` converge to `(∫ k) • v` as `ε → 0⁺`.
* `MeasureTheory.Measure.setIntegral_prod_eq_mul_smul_setIntegral_comp_smul`:
  `∫ z in s, f z = (c * c) • ∫ z in c⁻¹ • s, f (c • z)` on the plane `ℝ × ℝ`.
* `MeasureTheory.Measure.integral_comp_real_smul_complex`:
  `∫ z, g (t • z) = (t ^ 2)⁻¹ • ∫ z, g z` on `ℂ`, for every real `t`.
* `MeasureTheory.Measure.integrable_and_integral_prod_inv_pow_finrank_smul_comp_inv_smul`:
  dilation preserves integrability and the product integral for any s-finite parameter measure
  with almost everywhere positive parameter.
* `MeasureTheory.Measure.integrable_and_integral_Ioi_inv_pow_finrank_mul_fderiv_comp_inv_smul`:
  the ray pairing is integrable, and its integral factors as the mass of the profile times
  the negative of the test value at the origin.
-/

public section

namespace MeasureTheory.Measure

open Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Dilation scaling of the lower Lebesgue integral.** This is the counterpart, for `∫⁻`, of
`MeasureTheory.Measure.integral_comp_smul`; as there, `g` need not be measurable. -/
theorem lintegral_comp_smul (g : E → ℝ≥0∞) {r : ℝ} (hr : r ≠ 0) :
    ∫⁻ x, g (r • x) ∂μ = ENNReal.ofReal |(r ^ finrank ℝ E)⁻¹| * ∫⁻ x, g x ∂μ := by
  rw [← (measurableEmbedding_const_smul₀ hr).lintegral_map, map_addHaar_smul μ hr,
    lintegral_smul_measure, smul_eq_mul]

/-- Dilating the variable by `r⁻¹`, for `r ≠ 0`, multiplies a lower Lebesgue integral by
`|r ^ n|`, where `n` is the dimension of the ambient space. -/
theorem lintegral_comp_inv_smul (g : E → ℝ≥0∞) {r : ℝ} (hr : r ≠ 0) :
    ∫⁻ x, g (r⁻¹ • x) ∂μ = ENNReal.ofReal |r ^ finrank ℝ E| * ∫⁻ x, g x ∂μ := by
  rw [lintegral_comp_smul μ g (inv_ne_zero hr), inv_pow, inv_inv]

/-- **Homothety scaling of the lower Lebesgue integral.** Precomposing with the homothety of
ratio `r ≠ 0` about any centre `x` rescales a lower Lebesgue integral against an additive Haar
measure by `|(r ^ n)⁻¹|`, where `n` is the dimension of the ambient space. -/
theorem lintegral_comp_homothety (g : E → ℝ≥0∞) (x : E) {r : ℝ} (hr : r ≠ 0) :
    ∫⁻ y, g (AffineMap.homothety x r y) ∂μ =
      ENNReal.ofReal |(r ^ finrank ℝ E)⁻¹| * ∫⁻ y, g y ∂μ := by
  simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  rw [lintegral_sub_right_eq_self (fun z => g (r • z + x)) x,
    lintegral_comp_smul μ (fun z => g (z + x)) hr, lintegral_add_right_eq_self]

/-- **Homothety scaling of the Bochner integral.** Precomposing with the homothety of ratio `r`
about any centre `x` rescales a Bochner integral against an additive Haar measure by
`|(r ^ n)⁻¹|`, where `n` is the dimension of the ambient space. As for
`MeasureTheory.Measure.integral_comp_smul`, `g` need not be integrable and `r` may be `0`. -/
theorem integral_comp_homothety {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (x : E) (r : ℝ) :
    ∫ y, g (AffineMap.homothety x r y) ∂μ = |(r ^ finrank ℝ E)⁻¹| • ∫ y, g y ∂μ := by
  simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  rw [integral_sub_right_eq_self (fun z => g (r • z + x)) x,
    integral_comp_smul μ (fun z => g (z + x)) r, integral_add_right_eq_self]

/-- **Change of variables along segments from a centre.** For `t > 0`, the substitution
`w = x + t • (y - x)`, of Jacobian `t ^ n` where `n` is the dimension of the ambient space,
preserves the Bochner integral against an additive Haar measure:
`∫ y, t ^ n • g (x + t • (y - x)) ∂μ = ∫ w, g w ∂μ`. -/
theorem integral_pow_finrank_smul_comp_add_smul_sub {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : E → F) (x : E) {t : ℝ} (ht : 0 < t) :
    ∫ y, t ^ finrank ℝ E • g (x + t • (y - x)) ∂μ = ∫ w, g w ∂μ := by
  have h y : x + t • (y - x) = AffineMap.homothety x t y := by
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  simp_rw [h]
  rw [integral_smul, integral_comp_homothety, smul_smul, abs_of_pos (by positivity),
    mul_inv_cancel₀ (by positivity), one_smul]

/-- **The image of an additive Haar measure under an affine dilation.** For `r ≠ 0`, pushing an
additive Haar measure forward along `y ↦ c + r • y` multiplies it by `|(r ^ n)⁻¹|`, where `n` is the
dimension of the ambient space. -/
theorem map_addHaar_const_add_smul (c : E) {r : ℝ} (hr : r ≠ 0) :
    μ.map (fun y ↦ c + r • y) = ENNReal.ofReal |(r ^ finrank ℝ E)⁻¹| • μ := by
  calc μ.map (fun y ↦ c + r • y) = (μ.map (r • ·)).map (c + ·) :=
        (Measure.map_map (measurable_const_add c) (measurable_const_smul r)).symm
    _ = _ := by
        rw [map_addHaar_smul μ hr, Measure.map_smul _ (measurable_const_add c).aemeasurable,
          map_add_left_eq_self]

/-- **Affine scaling of a set lower Lebesgue integral.** Precomposing with `y ↦ c + r • y`,
`r ≠ 0`, and integrating over the preimage of a set `s` gives `|(r ^ n)⁻¹|` times the integral over
`s`, where `n` is the dimension of the ambient space. Neither `g` nor `s` need be measurable. -/
theorem setLIntegral_comp_add_smul (g : E → ℝ≥0∞) (c : E) {r : ℝ} (hr : r ≠ 0) (s : Set E) :
    ∫⁻ y in (fun y ↦ c + r • y) ⁻¹' s, g (c + r • y) ∂μ =
      ENNReal.ofReal |(r ^ finrank ℝ E)⁻¹| * ∫⁻ z in s, g z ∂μ := by
  have he : MeasurableEmbedding fun y : E ↦ c + r • y :=
    (measurableEmbedding_addLeft c).comp (measurableEmbedding_const_smul₀ hr)
  rw [← he.lintegral_map, ← he.restrict_map, map_addHaar_const_add_smul μ c hr,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

/-- **Affine scaling of the lower Lebesgue integral on `ℝ`.** Precomposing with `t ↦ a * t + b`,
`a ≠ 0`, rescales a lower Lebesgue integral against an additive Haar measure on `ℝ` by `|a⁻¹|`.
No measurability hypothesis on `g` is needed. -/
theorem lintegral_comp_mul_add (μ : Measure ℝ) [μ.IsAddHaarMeasure] (g : ℝ → ℝ≥0∞)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∫⁻ t, g (a * t + b) ∂μ = ENNReal.ofReal |a⁻¹| * ∫⁻ r, g r ∂μ := by
  have h := setLIntegral_comp_add_smul μ g b ha Set.univ
  simpa only [Set.preimage_univ, Measure.restrict_univ, finrank_self, pow_one, smul_eq_mul,
    add_comm b] using h

/-- **Affine scaling of a set lower Lebesgue integral, subtraction form.** Precomposing with
`y ↦ x - r • y`, `r ≠ 0`, and integrating over a set `s` gives `|(r ^ n)⁻¹|` times the integral
over `{z | r⁻¹ • (x - z) ∈ s}`, where `n` is the dimension of the ambient space. Neither `g` nor
`s` need be measurable. -/
theorem setLIntegral_comp_sub_smul (g : E → ℝ≥0∞) (x : E) {r : ℝ} (hr : r ≠ 0) (s : Set E) :
    ∫⁻ y in s, g (x - r • y) ∂μ = ENNReal.ofReal |(r ^ finrank ℝ E)⁻¹| *
      ∫⁻ z in (fun z ↦ r⁻¹ • (x - z)) ⁻¹' s, g z ∂μ := by
  have hpre : (fun y ↦ x + (-r) • y) ⁻¹' ((fun z ↦ r⁻¹ • (x - z)) ⁻¹' s) = s := by
    ext y
    simp only [Set.mem_preimage, sub_add_cancel_left, neg_smul, neg_neg, inv_smul_smul₀ hr]
  have h := setLIntegral_comp_add_smul μ g x (neg_ne_zero.2 hr) ((fun z ↦ r⁻¹ • (x - z)) ⁻¹' s)
  rw [hpre] at h
  simpa only [neg_smul, ← sub_eq_add_neg, abs_inv, abs_pow, abs_neg] using h

/-- **Affine scaling of a measure, subtraction form.** For `r ≠ 0`, the measure of a set `s` is
`|(r ^ n)⁻¹|` times the measure of `{z | r⁻¹ • (x - z) ∈ s}`, where `n` is the dimension of the
ambient space. The set `s` need not be measurable. -/
theorem measure_eq_ofReal_mul_measure_preimage_sub_smul (x : E) {r : ℝ} (hr : r ≠ 0) (s : Set E) :
    μ s = ENNReal.ofReal |(r ^ finrank ℝ E)⁻¹| * μ ((fun z ↦ r⁻¹ • (x - z)) ⁻¹' s) := by
  simpa only [setLIntegral_one] using setLIntegral_comp_sub_smul μ (fun _ ↦ 1) x hr s

open Metric in
/-- Over a ball `B(0, R)`, the integral of `y ↦ g (x - r • y)` is `μ (B(0, R))` times the average
of `g` over the ball `B(x, r R)`, for every `r > 0`. -/
theorem setLIntegral_ball_comp_sub_smul (g : E → ℝ≥0∞) (x : E) (R : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in ball 0 R, g (x - r • y) ∂μ = μ (ball 0 R) * ⨍⁻ z in ball x (r * R), g z ∂μ := by
  have hpre : (fun z ↦ r⁻¹ • (x - z)) ⁻¹' ball (0 : E) R = ball x (r * R) := by
    ext z
    simp only [Set.mem_preimage, mem_ball, dist_zero_right, norm_smul, norm_inv,
      Real.norm_of_nonneg hr.le, ← dist_eq_norm, dist_comm x, inv_mul_lt_iff₀ hr]
  rw [setLIntegral_comp_sub_smul μ g x hr.ne',
    measure_eq_ofReal_mul_measure_preimage_sub_smul μ x hr.ne', hpre, mul_assoc,
    measure_mul_setLAverage _ measure_ball_lt_top.ne]

/-- **Affine scaling of a set Bochner integral.** Precomposing with `y ↦ c + r • y` and integrating
over the preimage of a set `s` gives `|(r ^ n)⁻¹|` times the integral over `s`, where `n` is the
dimension of the ambient space. Neither `f` nor `s` need be measurable, `f` need not be integrable,
and, unlike `setLIntegral_comp_add_smul`, `r` may be `0`. This is the scalar case of
`LinearMap.integral_preimage_affine`. -/
theorem setIntegral_comp_add_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (c : E) (r : ℝ) (s : Set E) :
    ∫ y in (fun y ↦ c + r • y) ⁻¹' s, f (c + r • y) ∂μ =
      |(r ^ finrank ℝ E)⁻¹| • ∫ z in s, f z ∂μ := by
  have h := (r • LinearMap.id : E →ₗ[ℝ] E).integral_preimage_affine c f s μ
  simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.det_smul, LinearMap.det_id,
    mul_one] at h
  rw [h, abs_inv]

open Metric in
/-- **Affine change of variables on balls.** For `R > 0`, substituting `y = c + R • ζ` turns the
integral over the ball `B(0, r)` of `ζ ↦ f (c + R • ζ)` into `(R ^ n)⁻¹` times the integral of
`f` over `B(c, R r)`, where `n` is the dimension of the ambient space. The function `f` need not
be integrable. This is the ball case of
`MeasureTheory.Measure.setIntegral_comp_add_smul`. -/
theorem setIntegral_ball_comp_add_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (c : E) {R : ℝ} (hR : 0 < R) (r : ℝ) :
    ∫ ζ in ball 0 r, f (c + R • ζ) ∂μ = (R ^ finrank ℝ E)⁻¹ • ∫ y in ball c (R * r), f y ∂μ := by
  have hpre : (fun ζ ↦ c + R • ζ) ⁻¹' ball c (R * r) = ball 0 r := by
    ext ζ
    simp only [Set.mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_smul,
      Real.norm_of_nonneg hR.le, mul_lt_mul_iff_right₀ hR]
  rw [← hpre, setIntegral_comp_add_smul μ f c R, abs_of_pos (by positivity)]

open Metric in
/-- **Affine scaling of a Bochner integral over a ball.** For `R > 0`, the substitution
`z = R⁻¹ • (y - c)` maps the ball `B(c, R)` onto the unit ball, with Jacobian `R⁻ⁿ` where `n` is
the dimension of the ambient space:
`∫_{B(c, R)} g (R⁻¹ • (y - c)) dy = Rⁿ • ∫_{B(0, 1)} g(z) dz`. As for
`MeasureTheory.Measure.integral_comp_smul`, `g` need not be integrable. -/
theorem setIntegral_ball_comp_inv_smul_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (c : E) {R : ℝ} (hR : 0 < R) :
    ∫ y in ball c R, g (R⁻¹ • (y - c)) ∂μ = R ^ finrank ℝ E • ∫ z in ball 0 1, g z ∂μ := by
  have hmem (y : E) : R⁻¹ • (y - c) ∈ ball (0 : E) 1 ↔ y ∈ ball c R := by
    rw [mem_ball_zero_iff, mem_ball_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
      inv_mul_lt_iff₀ hR, mul_one]
  have hind : (ball c R).indicator (fun y ↦ g (R⁻¹ • (y - c))) =
      fun y ↦ (ball (0 : E) 1).indicator g (R⁻¹ • (y - c)) := by
    ext y
    by_cases hy : y ∈ ball c R
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((hmem y).2 hy)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt (hmem y).1 hy)]
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball, hind,
    integral_sub_right_eq_self (fun z ↦ (ball (0 : E) 1).indicator g (R⁻¹ • z)) c,
    integral_comp_inv_smul_of_nonneg μ _ hR.le]

/-- Multiplying the `i`-th coordinate of `ℝ^ι` by `cᵢ` is the linear map of the diagonal matrix
of the `cᵢ`. -/
private theorem mul_pi_eq_toLin'_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) :
    (fun (x : ι → ℝ) i ↦ c i * x i) = Matrix.toLin' (Matrix.diagonal c) := by
  funext x i
  simp [Matrix.mulVec_diagonal]

/-- The determinant of multiplying the `i`-th coordinate of `ℝ^ι` by `cᵢ` is `∏ᵢ cᵢ`. -/
private theorem det_toLin'_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) :
    LinearMap.det (Matrix.toLin' (Matrix.diagonal c)) = ∏ i, c i := by
  rw [Matrix.toLin'_apply', Matrix.det_mulVecLin, Matrix.det_diagonal]

/-- **Rescaling the coordinates of `ℝ^ι`.** The image of an additive Haar measure under the
map multiplying the `i`-th coordinate by `cᵢ ≠ 0` is the measure scaled by `|∏ᵢ cᵢ|⁻¹`. -/
theorem map_mul_pi_addHaar_eq_smul {ι : Type*} [Fintype ι] (μ : Measure (ι → ℝ))
    [μ.IsAddHaarMeasure] {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) :
    μ.map (fun x i ↦ c i * x i) = ENNReal.ofReal |∏ i, c i|⁻¹ • μ := by
  classical
  rw [mul_pi_eq_toLin'_diagonal, Measure.map_linearMap_addHaar_eq_smul_addHaar μ
    (det_toLin'_diagonal c ▸ Finset.prod_ne_zero_iff.2 fun i _ ↦ hc i), det_toLin'_diagonal,
    abs_inv]

open scoped Pointwise in
/-- **Dilation of a set integral over the plane.** For `c ≠ 0`, substituting `z = c • z'` in an
integral over a set `s ⊆ ℝ × ℝ` against a product of additive Haar measures contributes the
Jacobian `c * c`. This is `MeasureTheory.Measure.setIntegral_comp_smul` on `ℝ × ℝ`, where
`|(c ^ 2)⁻¹|` cancels against `c * c`. -/
theorem setIntegral_prod_eq_mul_smul_setIntegral_comp_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (μ ν : Measure ℝ) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (f : ℝ × ℝ → F) {c : ℝ} (hc : c ≠ 0) (s : Set (ℝ × ℝ)) :
    ∫ z in s, f z ∂μ.prod ν = (c * c) • ∫ z in c⁻¹ • s, f (c • z) ∂μ.prod ν := by
  rw [setIntegral_comp_smul (μ.prod ν) f _ hc, smul_inv_smul₀ hc, smul_smul]
  -- `finrank ℝ (ℝ × ℝ) = 2`, so the factor is `(c * c) * |(c ^ 2)⁻¹| = 1`.
  simp [finrank_prod, hc, ← sq]

/-- **The change of area of a real dilation of the complex plane.** For an additive Haar measure
on `ℂ`, pulling a function back by `z ↦ t • z` divides its integral by `t²`. This is
`MeasureTheory.Measure.integral_comp_smul` with `finrank ℝ ℂ = 2`; it holds for every `t`: at
`t = 0` both sides vanish, with the convention `0⁻¹ = 0`. -/
theorem integral_comp_real_smul_complex (μ : Measure ℂ) [μ.IsAddHaarMeasure] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℂ → F) (t : ℝ) :
    ∫ z, g (t • z) ∂μ = (t ^ 2)⁻¹ • ∫ z, g z ∂μ := by
  rw [integral_comp_smul, Complex.finrank_real_complex,
    abs_of_nonneg (inv_nonneg.2 (sq_nonneg t))]

end MeasureTheory.Measure

namespace TauCeti

open MeasureTheory

/-- Dilation of the argument of a real function by a positive factor `L⁻¹`
rescales its squared derivative integral by the same factor. -/
theorem integral_deriv_sq_comp_div (φ : ℝ → ℝ) {L : ℝ} (hLp : 0 < L) :
    (∫ x, deriv (fun y ↦ φ (y / L)) x ^ 2) = (∫ x, deriv φ x ^ 2) / L := by
  have hp (x : ℝ) :
      deriv (fun y ↦ φ (y / L)) x ^ 2 = L⁻¹ ^ 2 * deriv φ (x / L) ^ 2 := by
    simp only [div_eq_inv_mul, deriv_comp_mul_left, smul_eq_mul, mul_pow]
  simp_rw [hp]
  rw [integral_const_mul, Measure.integral_comp_div (fun y ↦ deriv φ y ^ 2) L,
    abs_of_pos hLp, smul_eq_mul]
  field_simp

/-- Affine change of variables `y = b + L u`, `L > 0`, in a Bochner integral on the line. -/
theorem integral_eq_smul_integral_add_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : ℝ → X) {L : ℝ} (hL : 0 < L) (b : ℝ) :
    ∫ y, F y = L • ∫ u, F (b + L * u) := by
  rw [Measure.integral_comp_mul_left (fun v ↦ F (b + v)) L, integral_add_left_eq_self,
    abs_of_pos (inv_pos.2 hL), smul_smul, mul_inv_cancel₀ hL.ne', one_smul]


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- Dilation of the measure by a nonzero scalar rescales the squared derivative energy by the
inverse square of that scalar. -/
theorem integral_sq_norm_fderiv_comp_smul {μ : Measure E} {f : E → ℝ} {a : ℝ} (ha : a ≠ 0) :
    ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ.map (fun x ↦ a • x) =
      (a ^ 2)⁻¹ * ∫ x, ‖fderiv ℝ (fun y ↦ f (a • y)) x‖ ^ 2 ∂μ := by
  rw [(measurableEmbedding_const_smul₀ (α := E) ha).integral_map, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [norm_fderiv_comp_smul a, mul_pow, sq_abs]
  field_simp

/-- Multiplying the `i`-th coordinate by `cᵢ` scales the integral against an additive Haar
measure on `ℝ^ι` by `|∏ᵢ cᵢ|⁻¹`. If some `cᵢ` is `0`, both sides are `0`. -/
theorem integral_comp_mul_pi {ι G : Type*} [Fintype ι] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure (ι → ℝ)} [μ.IsAddHaarMeasure] (c : ι → ℝ) (F : (ι → ℝ) → G) :
    ∫ x, F (fun i ↦ c i * x i) ∂μ = |∏ i, c i|⁻¹ • ∫ y, F y ∂μ := by
  classical
  -- The coordinatewise dilation is the linear map of the diagonal matrix of the `cᵢ`.
  have h := Measure.integral_comp_linearMap μ F (Matrix.toLin' (Matrix.diagonal c))
  rwa [← Measure.mul_pi_eq_toLin'_diagonal, Measure.det_toLin'_diagonal] at h


section Dilation

open Filter Module
open scoped ENNReal Topology

variable [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V]
  [IsScalarTower ℝ 𝕜 V]

omit [RCLike 𝕜] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V] in
/-- **Dilations preserve integrals.** For `ε > 0`, the dilation `y ↦ ε⁻ᵈ • g (ε⁻¹ • y)` of a
function `g` has the same integral as `g`. -/
theorem integral_inv_pow_finrank_smul_comp_inv_smul {ε : ℝ} (hε : 0 < ε) (g : E → V) :
    ∫ y, (ε ^ finrank ℝ E)⁻¹ • g (ε⁻¹ • y) ∂μ = ∫ y, g y ∂μ := by
  rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg μ g hε.le,
    inv_smul_smul₀ (pow_ne_zero _ hε.ne')]

omit [RCLike 𝕜] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V] in
open scoped Pointwise in
/-- **Dilations of set integrals.** For `ε > 0`, the integral over a set `s` of the dilation
`y ↦ ε⁻ᵈ • g (ε⁻¹ • y)` of a function `g` is the integral of `g` over `ε⁻¹ • s`. -/
theorem setIntegral_inv_pow_finrank_smul_comp_inv_smul {ε : ℝ} (hε : 0 < ε) (g : E → V)
    (s : Set E) :
    ∫ y in s, (ε ^ finrank ℝ E)⁻¹ • g (ε⁻¹ • y) ∂μ = ∫ y in ε⁻¹ • s, g y ∂μ := by
  rw [integral_smul, Measure.setIntegral_comp_smul_of_pos μ g s (inv_pos.2 hε), inv_pow, inv_inv,
    inv_smul_smul₀ (pow_ne_zero _ hε.ne')]

/-- **Rescaling an average against a dilated kernel.** For `ε > 0`, the average of `g` against
the dilation `ε⁻ᵈ k(ε⁻¹ • y)` of a kernel `k` is the average of `z ↦ g (ε • z)` against `k`. -/
theorem integral_comp_inv_smul_smul {ε : ℝ} (hε : 0 < ε) (k : E → 𝕜) (g : E → V) :
    ∫ y, ((ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) • g y ∂μ = ∫ z, k z • g (ε • z) ∂μ := by
  set G : E → V := fun z ↦ k z • g (ε • z)
  have h (y : E) :
      ((ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) • g y = (ε ^ finrank ℝ E)⁻¹ • G (ε⁻¹ • y) := by
    simp only [G, smul_assoc, smul_inv_smul₀ hε.ne']
  simp_rw [h]
  exact integral_inv_pow_finrank_smul_comp_inv_smul hε G

omit [MeasurableSpace E] [BorelSpace E] in
/-- On a zero-dimensional space every dilation `y ↦ ε⁻ᵈ • k (ε⁻¹ • y)` of `k` is `k` itself. -/
private theorem inv_pow_finrank_smul_comp_inv_smul_of_finrank_eq_zero {W : Type*} [MulAction ℝ W]
    (hd : finrank ℝ E = 0) (k : E → W) (ε : ℝ) (y : E) :
    (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y) = k y := by
  have : Subsingleton E := Module.finrank_zero_iff.1 hd
  simp only [hd, pow_zero, inv_one, one_smul, Subsingleton.elim (ε⁻¹ • y) y]

omit [RCLike 𝕜] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V] in
/-- **Dilations of an integrable function are integrable**, at every real scale `ε`. For
`ε ≠ 0` this is Mathlib's `MeasureTheory.Integrable.comp_smul`. For `ε = 0` the dilation
`y ↦ ε⁻ᵈ • k (ε⁻¹ • y)` is, by the conventions `0⁻¹ = 0` and `0 ^ d = 0`, the zero function in
positive dimension and `k` itself on a zero-dimensional space. So the `L¹` classes of the
dilations of `k` form a family indexed by all of `ℝ`. -/
theorem _root_.MeasureTheory.Integrable.inv_pow_finrank_smul_comp_inv_smul {k : E → V}
    (hk : Integrable k μ) (ε : ℝ) :
    Integrable (fun y ↦ (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) μ := by
  rcases eq_or_ne (finrank ℝ E) 0 with hd | hd
  · exact hk.congr (ae_of_all _ fun y ↦
      (inv_pow_finrank_smul_comp_inv_smul_of_finrank_eq_zero hd k ε y).symm)
  rcases eq_or_ne ε 0 with rfl | hε
  · simp [zero_pow hd]
  · exact (hk.comp_smul (inv_ne_zero hε)).smul _

omit [RCLike 𝕜] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V] in
/-- For `ε ≠ 0`, the dilation `y ↦ ε⁻ᵈ • k (ε⁻¹ • y)` of a function `k` has the same `L¹` norm
`∫ ‖k‖` as `k`. -/
theorem integral_norm_inv_pow_finrank_smul_comp_inv_smul (k : E → V) {ε : ℝ} (hε : ε ≠ 0) :
    ∫ y, ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)‖ ∂μ = ∫ y, ‖k y‖ ∂μ := by
  simp_rw [norm_smul, norm_inv, Real.norm_eq_abs]
  rw [integral_const_mul, Measure.integral_comp_inv_smul μ (fun y ↦ ‖k y‖) ε, smul_eq_mul,
    inv_mul_cancel_left₀ (abs_ne_zero.2 (pow_ne_zero _ hε))]

omit [RCLike 𝕜] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V] in
/-- At every real scale `ε`, the dilation `y ↦ ε⁻ᵈ • k (ε⁻¹ • y)` of a function `k` has `L¹`
norm at most `∫ ‖k‖`: with equality for `ε ≠ 0`, while for `ε = 0` the dilation is `0` in
positive dimension and `k` itself on a zero-dimensional space. -/
theorem integral_norm_inv_pow_finrank_smul_comp_inv_smul_le (k : E → V) (ε : ℝ) :
    ∫ y, ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)‖ ∂μ ≤ ∫ y, ‖k y‖ ∂μ := by
  rcases eq_or_ne (finrank ℝ E) 0 with hd | hd
  · simp only [inv_pow_finrank_smul_comp_inv_smul_of_finrank_eq_zero hd, le_refl]
  rcases eq_or_ne ε 0 with rfl | hε
  · simpa [zero_pow hd] using integral_nonneg fun y ↦ norm_nonneg (k y)
  · exact (integral_norm_inv_pow_finrank_smul_comp_inv_smul k hε).le

/-- For `ε ≠ 0`, `L¹`-normalized dilation preserves the lower Lebesgue integral of `g : E → ℝ≥0∞`
against an additive Haar measure:
`∫⁻ x, ENNReal.ofReal |(ε ^ finrank ℝ E)⁻¹| * g (ε⁻¹ • x) ∂μ = ∫⁻ x, g x ∂μ`. -/
theorem lintegral_ofReal_abs_inv_pow_finrank_mul_comp_inv_smul {ε : ℝ} (hε : ε ≠ 0)
    (g : E → ℝ≥0∞) :
    ∫⁻ x, ENNReal.ofReal |(ε ^ finrank ℝ E)⁻¹| * g (ε⁻¹ • x) ∂μ = ∫⁻ x, g x ∂μ := by
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Measure.lintegral_comp_inv_smul μ g hε, ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul,
    inv_mul_cancel₀ (pow_ne_zero _ hε), abs_one, ENNReal.ofReal_one, one_mul]

/-- For `ε > 0`, `L¹`-normalized dilation preserves the lower Lebesgue integral of `g : E → ℝ≥0∞`
against an additive Haar measure:
`∫⁻ x, ENNReal.ofReal (ε ^ finrank ℝ E)⁻¹ * g (ε⁻¹ • x) ∂μ = ∫⁻ x, g x ∂μ`. -/
theorem lintegral_ofReal_inv_pow_finrank_mul_comp_inv_smul {ε : ℝ} (hε : 0 < ε)
    (g : E → ℝ≥0∞) :
    ∫⁻ x, ENNReal.ofReal (ε ^ finrank ℝ E)⁻¹ * g (ε⁻¹ • x) ∂μ = ∫⁻ x, g x ∂μ := by
  simpa [abs_of_pos (inv_pos.2 (pow_pos hε _))] using
    lintegral_ofReal_abs_inv_pow_finrank_mul_comp_inv_smul (μ := μ) hε.ne' g

/-- **Dilations of an a.e. strongly measurable function are a.e. strongly measurable**, at every
real scale `ε`. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.inv_pow_finrank_smul_comp_inv_smul
    {W : Type*} [TopologicalSpace W] [SMul ℝ W] [ContinuousConstSMul ℝ W]
    {k : E → W} (hk : AEStronglyMeasurable k μ) (ε : ℝ) :
    AEStronglyMeasurable (fun y ↦ (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) μ := by
  rcases eq_or_ne ε 0 with rfl | hε
  · simp only [inv_zero, zero_smul]
    exact aestronglyMeasurable_const
  · exact (hk.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero hε))).const_smul _

/-- For `ε ≠ 0`, the dilation `y ↦ ε⁻ᵈ • k (ε⁻¹ • y)` of a function `k` has the same `L¹`
extended-norm integral `∫⁻ y, ‖k y‖ₑ ∂μ` as `k`. -/
theorem lintegral_eNorm_inv_pow_finrank_smul_comp_inv_smul
    {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (k : E → W) {ε : ℝ} (hε : ε ≠ 0) :
    ∫⁻ y, ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)‖ₑ ∂μ = ∫⁻ y, ‖k y‖ₑ ∂μ := by
  simp_rw [eNorm_smul, Real.eNorm_eq_ofReal_abs]
  exact lintegral_ofReal_abs_inv_pow_finrank_mul_comp_inv_smul hε fun y ↦ ‖k y‖ₑ

/-- At every real scale `ε`, the dilation `y ↦ ε⁻ᵈ • k (ε⁻¹ • y)` of a function `k` has `L¹`
extended-norm integral at most `∫⁻ y, ‖k y‖ₑ ∂μ`: with equality for `ε ≠ 0`, while for `ε = 0`
the dilation is `0` in positive dimension and `k` itself on a zero-dimensional space. -/
theorem lintegral_eNorm_inv_pow_finrank_smul_comp_inv_smul_le
    {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (k : E → W) (ε : ℝ) :
    ∫⁻ y, ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)‖ₑ ∂μ ≤ ∫⁻ y, ‖k y‖ₑ ∂μ := by
  rcases eq_or_ne (finrank ℝ E) 0 with hd | hd
  · simp only [inv_pow_finrank_smul_comp_inv_smul_of_finrank_eq_zero hd, le_refl]
  rcases eq_or_ne ε 0 with rfl | hε
  · simp [zero_pow hd]
  · exact (lintegral_eNorm_inv_pow_finrank_smul_comp_inv_smul k hε).le

/-- If `‖k y‖ ≤ M` almost everywhere, then at every real scale `ε`,
`‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)‖ ≤ |(ε ^ finrank ℝ E)⁻¹| * M` almost everywhere. -/
theorem ae_norm_inv_pow_finrank_smul_comp_inv_smul_le
    {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    {k : E → W} {M : ℝ} (hk : ∀ᵐ y ∂μ, ‖k y‖ ≤ M) (ε : ℝ) :
    ∀ᵐ y ∂μ, ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)‖ ≤ |(ε ^ finrank ℝ E)⁻¹| * M := by
  rcases eq_or_ne ε 0 with rfl | hε
  · rcases eq_or_ne (finrank ℝ E) 0 with hd | hd
    · filter_upwards [hk] with y hy
      rw [inv_pow_finrank_smul_comp_inv_smul_of_finrank_eq_zero hd]
      simpa [hd] using hy
    · exact Eventually.of_forall fun y ↦ by simp [zero_pow hd]
  · filter_upwards [(Measure.quasiMeasurePreserving_smul μ (inv_ne_zero hε)).ae hk] with y hy
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)

/-- **Dilations of an integrable kernel concentrate at the origin.** Let `k` be an integrable
real or complex kernel and let `g` be an almost everywhere strongly measurable, essentially
bounded function with values in a Banach space, continuous at `0`. Then the averages of `g`
against the dilations `k_ε(y) = ε⁻ᵈ k(ε⁻¹ • y)` converge to `(∫ k) • g 0` as `ε → 0⁺`. -/
theorem tendsto_integral_comp_inv_smul_smul [CompleteSpace V] {k : E → 𝕜} (hk : Integrable k μ)
    {g : E → V} (hg : AEStronglyMeasurable g μ) {C : ℝ} (hgC : ∀ᵐ y ∂μ, ‖g y‖ ≤ C)
    (hg₀ : ContinuousAt g 0) :
    Tendsto (fun ε : ℝ ↦ ∫ y, ((ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) • g y ∂μ)
      (𝓝[>] 0) (𝓝 ((∫ y, k y ∂μ) • g 0)) := by
  rw [← integral_smul_const]
  refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
    (integral_comp_inv_smul_smul hε k g).symm) ?_
  -- Dominated convergence: `z ↦ g (ε • z)` is bounded by `C` and tends to `g 0` as `ε → 0`.
  have hqmp {ε : ℝ} (hε : 0 < ε) := Measure.quasiMeasurePreserving_smul μ hε.ne'
  refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖k z‖ * C)
    (eventually_nhdsWithin_of_forall fun ε hε ↦
      hk.aestronglyMeasurable.smul (hg.comp_quasiMeasurePreserving (hqmp hε)))
    (eventually_nhdsWithin_of_forall fun ε hε ↦ by
      filter_upwards [(hqmp hε).ae hgC] with z hz
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left hz (norm_nonneg _))
    (hk.norm.mul_const _) (ae_of_all _ fun z ↦ ?_)
  have hz : Tendsto (fun ε : ℝ ↦ ε • z) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ ↦ ε • z) (𝓝 0) (𝓝 ((0 : ℝ) • z)) := tendsto_id.smul_const z
    rw [zero_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact (hg₀.tendsto.comp hz).const_smul (k z)

/-- **Averages against a kernel spread out by a large factor.** Let `φ` be essentially bounded and
continuous at `0`, and let `f` be integrable. Then `∫ y, φ (z - s • y) • f y ∂μ` converges to
`φ 0 • ∫ f` as `s → 0⁺` and `z → 0`. -/
theorem _root_.MeasureTheory.MemLp.tendsto_integral_comp_sub_smul_smul
    {𝕂 W : Type*} [NontriviallyNormedField 𝕂] [NormedAddCommGroup W] [NormedSpace 𝕂 W]
    [NormedSpace ℝ W] {φ : E → 𝕂} {f : E → W}
    (hφ : MemLp φ ∞ μ) (hφc : ContinuousAt φ 0) (hf : Integrable f μ) :
    Tendsto (fun p : ℝ × E ↦ ∫ y, φ (p.2 - p.1 • y) • f y ∂μ) (𝓝[>] 0 ×ˢ 𝓝 0)
      (𝓝 (φ 0 • ∫ y, f y ∂μ)) := by
  have : SMulCommClass ℝ 𝕂 W := (ContinuousConstSMul.smulCommClass_real 𝕂 W).symm
  have hq {p : ℝ × E} (hp : 0 < p.1) :
      QuasiMeasurePreserving (fun y ↦ p.2 - p.1 • y) μ μ :=
    (Measure.measurePreserving_sub_left μ p.2).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul μ hp.ne')
  have hpos : ∀ᶠ p : ℝ × E in 𝓝[>] 0 ×ˢ 𝓝 0, 0 < p.1 :=
    tendsto_fst.eventually self_mem_nhdsWithin
  rw [← integral_smul]
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ lpNorm φ ∞ μ * ‖f y‖)
    (hpos.mono fun p hp ↦ (hφ.aestronglyMeasurable.comp_quasiMeasurePreserving (hq hp)).smul
      hf.aestronglyMeasurable) (hpos.mono fun p hp ↦ ?_) (hf.norm.const_mul _)
    (ae_of_all _ fun y ↦ ?_)
  · filter_upwards [(hq hp).ae (ae_le_lpNorm_exponent_top hφ)] with y hy
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  · have hc : Continuous fun p : ℝ × E ↦ p.2 - p.1 • y := by fun_prop
    have h : Tendsto (fun p : ℝ × E ↦ p.2 - p.1 • y) (𝓝[>] 0 ×ˢ 𝓝 0) (𝓝 0) :=
      (hc.tendsto' (0, 0) 0 (by simp)).mono_left
        (by rw [nhds_prod_eq]; exact Filter.prod_mono nhdsWithin_le_nhds le_rfl)
    exact (hφc.tendsto.comp h).smul_const (f y)

omit [IsScalarTower ℝ 𝕜 V] in
/-- **Approximate identities at a Lebesgue value, quantitatively.** Let `k` be a real or complex
kernel vanishing outside `ball 0 R` with `‖k‖ ≤ K` almost everywhere, and let `ε > 0`. If `g` is
integrable on `ball 0 (ε * R)`, then for every vector `v` the average of `g` against the dilation
`k_ε(y) = ε⁻ᵈ k(ε⁻¹ • y)` differs from `(∫ k) • v` by at most
`K μ(ball 0 R) ⨍_{ball 0 (ε * R)} ‖g - v‖`. The argument adapts the proof of Mathlib's
`MeasureTheory.tendsto_integral_smul_of_tendsto_average_norm_sub` to non-normalized real or
complex dilated kernels. -/
theorem norm_integral_comp_inv_smul_smul_sub_le [CompleteSpace V] (k : E → 𝕜)
    (hk : AEStronglyMeasurable k μ) {R K : ℝ} (hkR : Function.support k ⊆ Metric.ball 0 R)
    (hkK : ∀ᵐ y ∂μ, ‖k y‖ ≤ K) {g : E → V} {ε : ℝ} (hε : 0 < ε)
    (hg : IntegrableOn g (Metric.ball 0 (ε * R)) μ) (v : V) :
    ‖∫ y, ((ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) • g y ∂μ - (∫ y, k y ∂μ) • v‖ ≤
      K * μ.real (Metric.ball 0 R) * ⨍ y in Metric.ball 0 (ε * R), ‖g y - v‖ ∂μ := by
  rcases le_or_gt R 0 with hR | hR
  · -- A kernel supported in an empty ball vanishes, and so do both sides.
    have hk0 : k = 0 := Function.support_eq_empty_iff.1
      (Set.subset_empty_iff.1 (hkR.trans (Metric.ball_eq_empty.2 hR).subset))
    simp [hk0, Metric.ball_eq_empty.2 hR]
  set kε : E → 𝕜 := fun y ↦ (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y) with hkε_def
  set B := Metric.ball (0 : E) (ε * R)
  have hB : μ B ≠ ∞ := measure_ball_lt_top.ne
  -- `k_ε` vanishes outside `B` and is bounded by `ε⁻ᵈ K` almost everywhere.
  have hsupp : Function.support kε ⊆ B := fun y hy ↦ by
    have hy' := hkR (right_ne_zero_of_smul hy)
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hε.le,
      inv_mul_lt_iff₀ hε] at hy'
    exact mem_ball_zero_iff.2 hy'
  have hqmp := Measure.quasiMeasurePreserving_smul μ (inv_ne_zero hε.ne')
  have hbound : ∀ᵐ y ∂μ, ‖kε y‖ ≤ (ε ^ finrank ℝ E)⁻¹ * K := by
    filter_upwards [hqmp.ae hkK] with y hy
    rw [hkε_def, norm_smul, norm_inv, norm_pow, Real.norm_of_nonneg hε.le]
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  have hkε : AEStronglyMeasurable kε μ := (hk.comp_quasiMeasurePreserving hqmp).const_smul _
  have hkε_int : Integrable kε μ := (integrableOn_iff_integrable_of_support_subset hsupp).1
    (Measure.integrableOn_of_bounded hB hkε (ae_restrict_of_ae hbound))
  have hint : Integrable (fun y ↦ kε y • g y) μ :=
    (integrableOn_iff_integrable_of_support_subset
      ((Function.support_smul_subset_left kε g).trans hsupp)).1
      (hg.smul_of_top_right (memLp_top_of_bound hkε.restrict _ (ae_restrict_of_ae hbound)))
  have hgv : IntegrableOn (fun y ↦ ‖g y - v‖) B μ := (hg.sub (integrableOn_const hB)).norm
  -- Since `∫ k_ε = ∫ k`, subtracting `(∫ k) • v` replaces `g` by `g - v`, which is integrated
  -- only over `B`.
  have hrw : ∫ y, kε y • g y ∂μ - (∫ y, k y ∂μ) • v = ∫ y in B, kε y • (g y - v) ∂μ := by
    rw [← integral_inv_pow_finrank_smul_comp_inv_smul hε k, ← integral_smul_const,
      ← integral_sub hint (hkε_int.smul_const v),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        rw [Function.notMem_support.1 fun h ↦ hy (hsupp h), zero_smul]]
    simp_rw [smul_sub]
  have hball : 0 < μ.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  calc ‖∫ y, kε y • g y ∂μ - (∫ y, k y ∂μ) • v‖
      ≤ ∫ y in B, (ε ^ finrank ℝ E)⁻¹ * K * ‖g y - v‖ ∂μ := by
        rw [hrw]
        refine norm_integral_le_of_norm_le (hgv.const_mul _) (ae_restrict_of_ae ?_)
        filter_upwards [hbound] with y hy
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
    _ = K * μ.real (Metric.ball 0 R) * ⨍ y in B, ‖g y - v‖ ∂μ := by
        rw [integral_const_mul, setAverage_eq, smul_eq_mul,
          Measure.addHaar_real_ball_of_pos μ 0 (mul_pos hε hR),
          Measure.addHaar_real_ball_of_pos μ 0 hR, mul_pow]
        field_simp

omit [IsScalarTower ℝ 𝕜 V] in
/-- **Approximate identities at a Lebesgue value.** Let `k` be an essentially bounded, compactly
supported real or complex kernel. If the mean oscillation `⨍_{ball 0 r} ‖g - v‖` of a function `g`,
integrable near `0`, around a vector `v` tends to zero as `r → 0⁺`, then the averages of `g` against
the dilations `k_ε(y) = ε⁻ᵈ k(ε⁻¹ • y)` converge to `(∫ k) • v` as `ε → 0⁺`. No continuity of
`g` is required, and `v` need not equal `g 0`: it is the Lebesgue value of `g` at `0`. -/
theorem tendsto_integral_comp_inv_smul_smul_of_tendsto_average_norm_sub [CompleteSpace V]
    (k : E → 𝕜) (hk : AEStronglyMeasurable k μ) (hk_supp : HasCompactSupport k) {K : ℝ}
    (hkK : ∀ᵐ y ∂μ, ‖k y‖ ≤ K) {g : E → V} (hg : IntegrableAtFilter g (𝓝 0) μ) {v : V}
    (hv : Tendsto (fun r ↦ ⨍ y in Metric.ball 0 r, ‖g y - v‖ ∂μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ ↦ ∫ y, ((ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) • g y ∂μ)
      (𝓝[>] 0) (𝓝 ((∫ y, k y ∂μ) • v)) := by
  obtain ⟨R₀, hR₀⟩ := hk_supp.isCompact.isBounded.subset_ball (0 : E)
  have hR : (0 : ℝ) < max R₀ 1 := one_pos.trans_le (le_max_right _ _)
  have hkR : Function.support k ⊆ Metric.ball 0 (max R₀ 1) :=
    (subset_tsupport k).trans (hR₀.trans (Metric.ball_subset_ball (le_max_left _ _)))
  -- The radii `ε * R` of the balls carrying the dilated kernels shrink to `0` from the right.
  have hεR : Tendsto (fun ε : ℝ ↦ ε * max R₀ 1) (𝓝[>] 0) (𝓝[>] 0) :=
    (tendsto_iff_comap.2 (comap_mulLeft_nhdsGT_zero hR).ge).congr fun _ ↦ mul_comm _ _
  have hint : ∀ᶠ r in 𝓝[>] (0 : ℝ), IntegrableOn g (Metric.ball 0 r) μ :=
    (((tendsto_closedBall_smallSets (0 : E)).eventually hg.eventually).filter_mono
      nhdsWithin_le_nhds).mono fun _ hr ↦ hr.mono_set Metric.ball_subset_closedBall
  have hlim := (hv.comp hεR).const_mul (K * μ.real (Metric.ball (0 : E) (max R₀ 1)))
  rw [mul_zero] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [hεR.eventually hint, self_mem_nhdsWithin] with ε hgε (hε : 0 < ε)
  exact norm_integral_comp_inv_smul_smul_sub_le k hk hkR hkK hε hgε v

end Dilation

end TauCeti

namespace MeasureTheory.Measure

open Filter Set

/-- If `t > 0` almost everywhere for an s-finite measure `ν`, dilation by `t⁻¹` in the first
coordinate, compensated by the inverse Haar Jacobian, preserves integrability and the integral
with respect to `μ.prod ν`. -/
theorem integrable_and_integral_prod_inv_pow_finrank_smul_comp_inv_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ν : Measure ℝ} [SFinite ν] (hν : ∀ᵐ t ∂ν, 0 < t)
    {F : E × ℝ → V} (hiF : Integrable F (μ.prod ν)) :
    Integrable (fun p : E × ℝ ↦ (p.2 ^ Module.finrank ℝ E)⁻¹ • F (p.2⁻¹ • p.1, p.2))
      (μ.prod ν) ∧
    (∫ p : E × ℝ, (p.2 ^ Module.finrank ℝ E)⁻¹ • F (p.2⁻¹ • p.1, p.2)
      ∂(μ.prod ν)) = ∫ p, F p ∂(μ.prod ν) := by
  let n := Module.finrank ℝ E
  let G (p : E × ℝ) := (p.2 ^ n)⁻¹ • F (p.2⁻¹ • p.1, p.2)
  have hdil : QuasiMeasurePreserving (fun p : E × ℝ ↦ (p.2⁻¹ • p.1, p.2))
      (μ.prod ν) (μ.prod ν) := by
    have hm : Measurable (fun p : E × ℝ ↦ (p.2⁻¹ • p.1, p.2)) := by fun_prop
    refine ⟨hm.aemeasurable, AbsolutelyContinuous.mk fun s hs hzero ↦ ?_⟩
    rw [map_apply hm hs, prod_apply_symm (hm hs)]
    rw [prod_apply_symm hs, lintegral_eq_zero_iff (measurable_measure_prodMk_right hs)] at hzero
    apply (lintegral_eq_zero_iff (measurable_measure_prodMk_right (hm hs))).mpr
    filter_upwards [hν, hzero] with t (ht : 0 < t) h
    exact (quasiMeasurePreserving_smul μ (inv_ne_zero ht.ne')).preimage_null h
  have hmG : AEStronglyMeasurable G (μ.prod ν) :=
    (measurable_snd.pow_const n).inv.aestronglyMeasurable.smul
      (hiF.aestronglyMeasurable.comp_quasiMeasurePreserving hdil)
  obtain ⟨hslices, hnorm⟩ := (integrable_prod_iff' hiF.aestronglyMeasurable).mp hiF
  have hiG : Integrable G (μ.prod ν) := by
    refine (integrable_prod_iff' hmG).mpr ⟨?_, ?_⟩
    · exact hslices.mono fun t hf ↦ hf.inv_pow_finrank_smul_comp_inv_smul t
    · apply hnorm.congr
      filter_upwards [hν] with t (ht : 0 < t)
      exact (TauCeti.integral_norm_inv_pow_finrank_smul_comp_inv_smul (μ := μ)
        (fun x ↦ F (x, t)) ht.ne').symm
  refine ⟨hiG, ?_⟩
  rw [integral_prod_symm _ hiG, integral_prod_symm _ hiF]
  apply integral_congr_ae
  filter_upwards [hν] with t (ht : 0 < t)
  exact TauCeti.integral_inv_pow_finrank_smul_comp_inv_smul (μ := μ) ht (fun x ↦ F (x, t))

/-- The integral of a profile paired with the derivative along positively dilated rays
factors as the mass of the profile times the negative of the test value at the origin. -/
theorem integrable_and_integral_Ioi_inv_pow_finrank_mul_fderiv_comp_inv_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {H φ : E → ℝ} (hiH : Integrable H μ)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Integrable (fun p : E × ℝ ↦ (p.2 ^ Module.finrank ℝ E)⁻¹ *
        (H (p.2⁻¹ • p.1) * fderiv ℝ φ p.1 (p.2⁻¹ • p.1)))
      (μ.prod (volume.restrict (Ioi (0 : ℝ)))) ∧
    (∫ x, ∫ t in Ioi (0 : ℝ), (t ^ Module.finrank ℝ E)⁻¹ *
        (H (t⁻¹ • x) * fderiv ℝ φ x (t⁻¹ • x)) ∂volume ∂μ) =
      (∫ x, H x ∂μ) * (-φ 0) := by
  obtain ⟨C, hC⟩ := hc.exists_integral_Ioi_norm_fderiv_apply_ray_le hφ
  let ν := volume.restrict (Ioi (0 : ℝ))
  let F (p : E × ℝ) := H p.1 * fderiv ℝ φ (p.2 • p.1) p.1
  let G (p : E × ℝ) := (p.2 ^ Module.finrank ℝ E)⁻¹ *
    (H (p.2⁻¹ • p.1) * fderiv ℝ φ p.1 (p.2⁻¹ • p.1))
  have hd := hφ.continuous_fderiv (by decide)
  have hmF : AEStronglyMeasurable F (μ.prod ν) := hiH.aestronglyMeasurable.comp_fst.mul
    ((hd.comp (continuous_snd.smul continuous_fst)).clm_apply continuous_fst).aestronglyMeasurable
  have hiF : Integrable F (μ.prod ν) := by
    refine (integrable_prod_iff hmF).mpr ⟨?_, ?_⟩
    · exact ae_of_all _ fun z ↦ (hC z).1.const_mul (H z)
    · apply (hiH.norm.mul_const C).mono' (hmF.norm.integral_prod_right')
      filter_upwards with z
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      simp only [F, norm_mul, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hC z).2 (norm_nonneg _)
  obtain ⟨hi, he⟩ := integrable_and_integral_prod_inv_pow_finrank_smul_comp_inv_smul μ
    (ν := ν) (ae_restrict_mem measurableSet_Ioi) hiF
  have hG : (fun p : E × ℝ ↦ (p.2 ^ Module.finrank ℝ E)⁻¹ • F (p.2⁻¹ • p.1, p.2))
      =ᵐ[μ.prod ν] G := by
    have ht : ∀ᵐ t ∂ν, 0 < t := ae_restrict_mem measurableSet_Ioi
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ)).ae ht] with p hp
    simp [F, G, smul_inv_smul₀ (ne_of_gt hp)]
  have hiG := hi.congr hG
  refine ⟨hiG, ?_⟩
  rw [← integral_prod _ hiG, ← (integral_congr_ae hG), he, integral_prod _ hiF,
    ← integral_mul_const]
  apply integral_congr_ae
  have hz : ∀ᵐ z ∂μ, z ≠ (0 : E) := by simp [ae_iff]
  filter_upwards [hz] with z hz'
  have hray : (∫ t in Ioi (0 : ℝ), fderiv ℝ φ (t • z) z) = -φ 0 := by
    simpa only [zero_add] using hc.integral_Ioi_fderiv_apply_ray hφ 0 hz'
  simp only [F, ν, integral_const_mul, hray]

end MeasureTheory.Measure
