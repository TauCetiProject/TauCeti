/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.MeasureTheory.Integral.SchurTest
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Scale-`r` Poisson-type kernel bounds

Let `E` be a finite-dimensional real normed space with an additive Haar measure `mu`.  This file
proves integrability and integral bounds, uniform in `r` and `x`, for the scale-`r` Poisson-type
kernel `y ↦ r ^ δ / (r + ‖x - y‖) ^ (dim E + δ)`, `0 < δ`, `0 ≤ r`: the row and column estimates in
Schur's test for operators whose kernels are dominated by it, as in the `T(1)` theorem.

For a kernel `a` on `E × E` with `a x y` almost everywhere at most `w` times the scale-`r` kernel,
Schur's test bounds the form `∫∫ f x * a x y * g y` by `w * (mu.real (ball 0 1) * (1 + dim E / δ))`
times the norms of `f` in `Lᵖ` and of `g` in `L^q`, for Hölder conjugate `p` and `q`.

The file then sums over the scales. Let `a j k` be kernels on `E × E`, indexed by pairs of elements
of a countable additive group (the scales, `ℤ` in the dyadic case), such that `a j k x y` is almost
everywhere at most `w (j - k)` times the scale-`r j k` kernel, for some scales `r j k ≥ 0`. Schur's
test in the space variables and then in the indices bounds the form
`∑ j, ∑ k, ∫∫ f j x * a j k x y * g k y`, for Hölder conjugate `p` and `q`, by
`(∑ m, w m) * (mu.real (ball 0 1) * (1 + dim E / δ))` times the norms of `f` in `ℓᵖ(Lᵖ)` and of `g`
in `ℓ^q(L^q)`. No relation between the scales `r j k` is assumed.

## Main declarations

* `TauCeti.integral_one_add_norm_rpow_neg_le`: the explicit bound at `r = 1`, `x = 0`.
* `TauCeti.integrable_rpow_div_add_norm_sub_rpow`, `TauCeti.integral_rpow_div_add_norm_sub_rpow_le`,
  and `TauCeti.lintegral_rpow_div_add_norm_sub_rpow_le`: integrability, and the uniform bound
  `mu.real (ball 0 1) * (1 + dim E / δ)` for the integral and the lower integral.
* `TauCeti.lintegral_lintegral_mul_mul_le_of_le_rpow_div`: the bound for the form of a kernel
  dominated by the kernel of one scale.
* `TauCeti.tsum_tsum_lintegral_lintegral_mul_mul_le_of_le_rpow_div`: the bound summed over all
  scales, for a weight `w` on a countable additive group.
* `TauCeti.tsum_tsum_lintegral_lintegral_mul_mul_le_of_le_pow_natAbs`: the same for the weight
  `A * b ^ |j - k|` on `ℤ`, `0 ≤ b < 1`, with the constant
  `A * ((1 + b) * (1 - b)⁻¹) * (mu.real (ball 0 1) * (1 + dim E / δ))`.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund
  operators*, Ann. of Math. 120 (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {mu : Measure E} [mu.IsAddHaarMeasure]

/-- Explicit bound for the integral of a shifted norm power: for `0 < δ` and any additive Haar
measure `mu`, `∫ (1 + ‖y‖) ^ (-(dim E + δ)) ∂mu ≤ mu.real (ball 0 1) * (1 + dim E / δ)`. -/
theorem integral_one_add_norm_rpow_neg_le {δ : ℝ} (hδ : 0 < δ) :
    ∫ y : E, (1 + ‖y‖) ^ (-((Module.finrank ℝ E : ℝ) + δ)) ∂mu ≤
      mu.real (ball (0 : E) 1) * (1 + (Module.finrank ℝ E : ℝ) / δ) := by
  have hint := integrable_one_add_norm (μ := mu) (r := (Module.finrank ℝ E : ℝ) + δ) (by linarith)
  have hout : IntegrableOn (fun y : E ↦ ‖y‖ ^ (-((Module.finrank ℝ E : ℝ) + δ)))
      (closedBall 0 1)ᶜ mu := by
    simpa using integrableOn_norm_sub_rpow_compl_closedBall (mu := mu)
      (s := -((Module.finrank ℝ E : ℝ) + δ)) (by linarith) one_pos (0 : E)
  have hball : ∫ y in closedBall (0 : E) 1, (1 + ‖y‖) ^ (-((Module.finrank ℝ E : ℝ) + δ)) ∂mu ≤
      mu.real (ball (0 : E) 1) := by
    refine (setIntegral_mono_on hint.integrableOn
      (integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne)
      measurableSet_closedBall fun y _ ↦ Real.rpow_le_one_of_one_le_of_nonpos
        (le_add_of_nonneg_right (norm_nonneg y))
        (neg_nonpos.2 (by positivity))).trans_eq ?_
    simp [mu.addHaar_real_closedBall (0 : E) zero_le_one]
  have hcompl : ∫ y in (closedBall (0 : E) 1)ᶜ,
      (1 + ‖y‖) ^ (-((Module.finrank ℝ E : ℝ) + δ)) ∂mu ≤
        mu.real (ball (0 : E) 1) * ((Module.finrank ℝ E : ℝ) / δ) := by
    refine (setIntegral_mono_on hint.integrableOn hout measurableSet_closedBall.compl
      fun y hy ↦ Real.rpow_le_rpow_of_nonpos (one_pos.trans (by simpa using hy))
        (le_add_of_nonneg_left zero_le_one) (neg_nonpos.2 (by positivity))).trans_eq ?_
    rw [integral_norm_rpow_compl_closedBall (by linarith) zero_le_one, Real.one_rpow]
    ring
  rw [← integral_add_compl measurableSet_closedBall hint, mul_one_add]
  exact add_le_add hball hcompl

/-- The scale-`r` Poisson-type kernel `y ↦ r ^ δ / (r + ‖x - y‖) ^ (dim E + δ)` is integrable
with respect to any additive Haar measure `mu` for `0 < δ` and `0 ≤ r`. -/
theorem integrable_rpow_div_add_norm_sub_rpow {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) (x : E) :
    Integrable (fun y : E ↦ r ^ δ / (r + ‖x - y‖) ^ ((Module.finrank ℝ E : ℝ) + δ)) mu := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [Real.zero_rpow hδ.ne']
  refine (((integrable_add_norm_rpow_neg mu (q := (Module.finrank ℝ E : ℝ) + δ) (by linarith)
    hr).comp_sub_left x).const_mul (r ^ δ)).congr (ae_of_all _ fun y ↦ ?_)
  beta_reduce
  rw [Real.rpow_neg (by positivity), div_eq_mul_inv]

/-- Uniform Haar-integral bound for the scale-`r` Poisson-type kernel
`y ↦ r ^ δ / (r + ‖x - y‖) ^ (dim E + δ)`: its integral over `E` is at most
`mu.real (ball 0 1) * (1 + dim E / δ)`, independent of `r ≥ 0` and `x ∈ E`. -/
theorem integral_rpow_div_add_norm_sub_rpow_le {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) (x : E) :
    ∫ y : E, r ^ δ / (r + ‖x - y‖) ^ ((Module.finrank ℝ E : ℝ) + δ) ∂mu ≤
      mu.real (ball (0 : E) 1) * (1 + (Module.finrank ℝ E : ℝ) / δ) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [Real.zero_rpow hδ.ne', zero_div, integral_zero]; positivity
  have hker (y : E) : r ^ δ / (r + ‖x - y‖) ^ ((Module.finrank ℝ E : ℝ) + δ) =
      r ^ δ * (r + ‖x - y‖) ^ (-((Module.finrank ℝ E : ℝ) + δ)) := by
    rw [Real.rpow_neg (by positivity), div_eq_mul_inv]
  have hexp : δ + ((Module.finrank ℝ E : ℝ) - ((Module.finrank ℝ E : ℝ) + δ)) = 0 := by ring
  simp_rw [hker]
  rw [integral_const_mul,
    integral_sub_left_eq_self (fun y : E ↦ (r + ‖y‖) ^ (-((Module.finrank ℝ E : ℝ) + δ))) mu x,
    integral_add_norm_rpow_neg mu _ hr, ← mul_assoc, ← Real.rpow_add hr, hexp,
    Real.rpow_zero, one_mul]
  exact integral_one_add_norm_rpow_neg_le hδ

/-- Uniform lower-integral bound for the scale-`r` Poisson-type kernel
`y ↦ r ^ δ / (r + ‖x - y‖) ^ (dim E + δ)`: its lower integral over `E` is at most
`ENNReal.ofReal (mu.real (ball 0 1) * (1 + dim E / δ))`, independent of `r ≥ 0` and `x ∈ E`. -/
theorem lintegral_rpow_div_add_norm_sub_rpow_le {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) (x : E) :
    ∫⁻ y : E, ENNReal.ofReal (r ^ δ / (r + ‖x - y‖) ^ ((Module.finrank ℝ E : ℝ) + δ)) ∂mu ≤
      ENNReal.ofReal (mu.real (ball (0 : E) 1) * (1 + (Module.finrank ℝ E : ℝ) / δ)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_rpow_div_add_norm_sub_rpow hδ hr x)
    (ae_of_all _ fun y ↦ by positivity)]
  exact ENNReal.ofReal_le_ofReal (integral_rpow_div_add_norm_sub_rpow_le hδ hr x)

/-- **Schur's test at one scale.** Let `mu` be an additive Haar measure on `E`, let `0 < δ` and
`0 ≤ r`, and let the kernel `a` satisfy
`a x y ≤ w * (r ^ δ / (r + ‖x - y‖) ^ (dim E + δ))` for almost every `x` and almost every `y`.
Then, for Hölder conjugate `p` and `q`, `∫∫ f x * a x y * g y` is at most
`w * (mu.real (ball 0 1) * (1 + dim E / δ)) * ‖f‖_p * ‖g‖_q`. -/
theorem lintegral_lintegral_mul_mul_le_of_le_rpow_div {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r)
    {w : ℝ≥0∞} {a : E → E → ℝ≥0∞}
    (ha : ∀ᵐ x ∂mu, ∀ᵐ y ∂mu, a x y ≤ w *
      ENNReal.ofReal (r ^ δ / (r + ‖x - y‖) ^ ((Module.finrank ℝ E : ℝ) + δ)))
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (f g : E → ℝ≥0∞) :
    ∫⁻ x, ∫⁻ y, f x * (a x y * g y) ∂mu ∂mu ≤
      w * ENNReal.ofReal (mu.real (ball (0 : E) 1) * (1 + (Module.finrank ℝ E : ℝ) / δ)) *
        eLpNorm f p mu * eLpNorm g q mu := by
  have hmeas : Measurable (Function.uncurry fun x y : E ↦ w *
      ENNReal.ofReal (r ^ δ / (r + ‖x - y‖) ^ ((Module.finrank ℝ E : ℝ) + δ))) := by
    simp only [Function.uncurry_def]
    fun_prop
  have hrow (x : E) : ∫⁻ y, w * ENNReal.ofReal
      (r ^ δ / (r + ‖x - y‖) ^ ((Module.finrank ℝ E : ℝ) + δ)) ∂mu ≤
        w * ENNReal.ofReal (mu.real (ball (0 : E) 1) * (1 + (Module.finrank ℝ E : ℝ) / δ)) := by
    rw [lintegral_const_mul _ (by fun_prop)]
    gcongr
    exact lintegral_rpow_div_add_norm_sub_rpow_le hδ hr x
  refine (lintegral_mono_ae (ha.mono fun x hx ↦ lintegral_mono_ae
    (hx.mono fun y hy ↦ by gcongr))).trans
      (hmeas.aemeasurable.lintegral_lintegral_mul_mul_le_mul_eLpNorm_mul_eLpNorm
        (ae_of_all _ hrow) (ae_of_all _ fun y ↦ ?_))
  simpa only [norm_sub_rev] using hrow y

/-- **Schur's test summed over all scales.** Let `mu` be an additive Haar measure on `E`, let
`0 < δ`, let `G` be a countable additive group with measurable singletons, and let the kernels
`a j k`, `j k : G`, satisfy
`a j k x y ≤ w (j - k) * (r j k ^ δ / (r j k + ‖x - y‖) ^ (dim E + δ))` for almost every `x` and
almost every `y`, with arbitrary scales `r j k ≥ 0`. Then, for Hölder conjugate `p` and `q`,
`∑ j, ∑ k, ∫∫ f j x * a j k x y * g k y` is at most
`(∑ m, w m) * (mu.real (ball 0 1) * (1 + dim E / δ))` times the `ℓᵖ` norm of `j ↦ ‖f j‖_p` and the
`ℓ^q` norm of `k ↦ ‖g k‖_q`. -/
theorem tsum_tsum_lintegral_lintegral_mul_mul_le_of_le_rpow_div {G : Type*} [AddGroup G]
    [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G] {δ : ℝ} (hδ : 0 < δ)
    {r : G → G → ℝ} (hr : ∀ j k, 0 ≤ r j k) {w : G → ℝ≥0∞} {a : G → G → E → E → ℝ≥0∞}
    (ha : ∀ j k, ∀ᵐ x ∂mu, ∀ᵐ y ∂mu, a j k x y ≤ w (j - k) *
      ENNReal.ofReal (r j k ^ δ / (r j k + ‖x - y‖) ^ ((Module.finrank ℝ E : ℝ) + δ)))
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (f g : G → E → ℝ≥0∞) :
    ∑' j, ∑' k, ∫⁻ x, ∫⁻ y, f j x * (a j k x y * g k y) ∂mu ∂mu ≤
      (∑' m, w m) *
        ENNReal.ofReal (mu.real (ball (0 : E) 1) * (1 + (Module.finrank ℝ E : ℝ) / δ)) *
        eLpNorm (fun j ↦ eLpNorm (f j) p mu) p Measure.count *
        eLpNorm (fun k ↦ eLpNorm (g k) q mu) q Measure.count := by
  set S := ENNReal.ofReal (mu.real (ball (0 : E) 1) * (1 + (Module.finrank ℝ E : ℝ) / δ))
  -- Schur's test in the space variables, for one pair of scales.
  have hpair (j k : G) : ∫⁻ x, ∫⁻ y, f j x * (a j k x y * g k y) ∂mu ∂mu ≤
      w (j - k) * S * eLpNorm (f j) p mu * eLpNorm (g k) q mu :=
    lintegral_lintegral_mul_mul_le_of_le_rpow_div hδ (hr j k) (ha j k) (f j) (g k)
  -- Schur's test in the indices, for the kernel `w (j - k) * S`.
  have h := tsum_tsum_mul_mul_le_mul_eLpNorm_mul_eLpNorm (p := p) (q := q) (fun m ↦ w m * S)
    (fun j ↦ eLpNorm (f j) p mu) (fun k ↦ eLpNorm (g k) q mu)
  rw [ENNReal.tsum_mul_right] at h
  exact (tsum_le_tsum fun j ↦ tsum_le_tsum fun k ↦
    (hpair j k).trans_eq (by ring)).trans h

/-- **Schur's test summed over all scales, geometric decay.** Let `mu` be an additive Haar measure
on `E`, let `0 < δ` and `0 ≤ b < 1`, and let the kernels `a j k`, `j k : ℤ`, satisfy
`a j k x y ≤ A * b ^ |j - k| * (r j k ^ δ / (r j k + ‖x - y‖) ^ (dim E + δ))` for almost every `x`
and almost every `y`, with arbitrary scales `r j k ≥ 0`. Then, for Hölder conjugate `p` and `q`,
`∑ j, ∑ k, ∫∫ f j x * a j k x y * g k y` is at most
`A * ((1 + b) * (1 - b)⁻¹) * (mu.real (ball 0 1) * (1 + dim E / δ))` times the `ℓᵖ` norm of
`j ↦ ‖f j‖_p` and the `ℓ^q` norm of `k ↦ ‖g k‖_q`. For `b = 2 ^ (-ε)`,
`0 < ε`, the decay is `2 ^ (-ε * |j - k|)`. -/
theorem tsum_tsum_lintegral_lintegral_mul_mul_le_of_le_pow_natAbs {δ : ℝ} (hδ : 0 < δ)
    {r : ℤ → ℤ → ℝ} (hr : ∀ j k, 0 ≤ r j k) {A b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    {a : ℤ → ℤ → E → E → ℝ≥0∞}
    (ha : ∀ j k, ∀ᵐ x ∂mu, ∀ᵐ y ∂mu, a j k x y ≤ ENNReal.ofReal (A * b ^ (j - k).natAbs *
      (r j k ^ δ / (r j k + ‖x - y‖) ^ ((Module.finrank ℝ E : ℝ) + δ))))
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (f g : ℤ → E → ℝ≥0∞) :
    ∑' j, ∑' k, ∫⁻ x, ∫⁻ y, f j x * (a j k x y * g k y) ∂mu ∂mu ≤
      ENNReal.ofReal (A * ((1 + b) * (1 - b)⁻¹) *
        (mu.real (ball (0 : E) 1) * (1 + (Module.finrank ℝ E : ℝ) / δ))) *
        eLpNorm (fun j ↦ eLpNorm (f j) p mu) p Measure.count *
        eLpNorm (fun k ↦ eLpNorm (g k) q mu) q Measure.count := by
  have hsum : ∑' m : ℤ, ENNReal.ofReal (A * b ^ m.natAbs) =
      ENNReal.ofReal (A * ((1 + b) * (1 - b)⁻¹)) := by
    simp_rw [ENNReal.ofReal_mul' (pow_nonneg hb₀ _)]
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg hb₀ _)
      (summable_pow_natAbs hb₀ hb₁), tsum_pow_natAbs hb₀ hb₁, ENNReal.ofReal_mul'
      (mul_nonneg (by linarith) (inv_nonneg.2 (by linarith)))]
  rw [ENNReal.ofReal_mul' (by positivity), ← hsum]
  refine tsum_tsum_lintegral_lintegral_mul_mul_le_of_le_rpow_div hδ hr
    (w := fun m ↦ .ofReal (A * b ^ m.natAbs))
    (fun j k ↦ (ha j k).mono fun x hx ↦ hx.mono fun y hy ↦ hy.trans_eq ?_) f g
  have := hr j k
  exact ENNReal.ofReal_mul' (by positivity)

end TauCeti
