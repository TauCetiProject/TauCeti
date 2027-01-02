/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Exp.NegAbs
import TauCeti.Analysis.Fourier.IntegrableUniqueness
import TauCeti.Basic.Real.Sign
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# The Bessel kernel

On a finite-dimensional real inner product space `E` of dimension `n`, the Bessel potential
`J^{-δ}` of order `δ > 0`, the Fourier multiplier with symbol `(1 + ‖ξ‖²) ^ (-δ / 2)` in Mathlib's
normalization `𝓕 f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`, is convolution with the **Bessel kernel**

`G_δ(x) = Γ(δ/2)⁻¹ ∫₀^∞ t ^ (δ/2 - 1) e^{-t} K_{t / (4π²)}(x) dt`,

where `K_t` is the heat kernel (`TauCeti.heatKernel`). This is the subordination of the Bessel
potential to the heat semigroup: the Gamma integral
`(1 + ‖ξ‖²) ^ (-δ / 2) = Γ(δ/2)⁻¹ ∫₀^∞ t ^ (δ/2 - 1) e^{-t (1 + ‖ξ‖²)} dt` writes the symbol as an
average of the Gaussians `e^{-t ‖ξ‖²} = 𝓕 K_{t / (4π²)}(ξ)`.

The kernel is nonnegative, has mass one, and is the inverse Fourier transform of the Bessel
symbol. For `0 < δ < n` it is dominated by the Riesz kernel of order `δ`:
`G_δ(x) ≤ Γ((n - δ)/2) / Γ(δ/2) · π ^ (δ - n/2) · ‖x‖ ^ (δ - n)` for `x ≠ 0`, obtained by
dropping the factor `e^{-t}` and evaluating the remaining Gamma integral. Together with the
Hardy–Littlewood–Sobolev inequality this gives the Sobolev embedding of Bessel-potential spaces.
For `δ > n` the kernel is continuous, the heat kernels `K_t(x) ≤ K_t(0)` giving an integrable
bound uniform in `x`.

On the line the kernel of order two has the closed form `G₂(x) = π e^{-2π|x|}`, so that `J^{-2}`,
the Fourier multiplier with symbol `(1 + ξ²)⁻¹`, is convolution with a two-sided exponential. Both
sides are continuous integrable functions with Fourier transform `(1 + ξ²)⁻¹`
(`TauCeti.fourier_exp_neg_mul_abs`), so they agree everywhere. Its derivative in a direction `m`
off the origin, `K_m(x) = -2π² m sign(x) e^{-2π|x|}`, is integrable with Fourier transform
`2πi m ξ (1 + ξ²)⁻¹`, the symbol of `∂_m J^{-2}`, and has `L¹` norm at most `2π |m|`.

## Main declarations

* `TauCeti.besselKernel`: the Bessel kernel `G_δ`.
* `TauCeti.besselKernel_nonneg`, `TauCeti.besselKernel_neg`: it is nonnegative and even.
* `TauCeti.integrable_besselKernel`, `TauCeti.integral_besselKernel`: it is integrable with mass
  one.
* `TauCeti.fourier_besselKernel`: its Fourier transform is `(1 + ‖ξ‖²) ^ (-δ / 2)`.
* `TauCeti.besselKernel_le_mul_norm_rpow`: the bound by the Riesz kernel of order `δ`.
* `TauCeti.memLp_besselKernel`: for `0 < δ < n` it lies in `L^q` for `1 ≤ q < ∞` with
  `(n - δ) q < n`.
* `TauCeti.continuous_besselKernel`: it is continuous for `δ > n`.
* `TauCeti.besselKernel_two_eq_pi_mul_exp`: on `ℝ`, `G₂(x) = π e^{-2π|x|}`.
* `TauCeti.lineDerivBesselKernelTwo`: the kernel `-2π² m sign(x) e^{-2π|x|}` of `∂_m J^{-2}` on
  `ℝ`, with its Fourier transform `TauCeti.fourier_lineDerivBesselKernelTwo` and `L¹` bound
  `TauCeti.eLpNorm_lineDerivBesselKernelTwo_one_le`.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V,
  §3.1.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., §1.2.2.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Real Set
open scoped FourierTransform RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **Bessel kernel** of order `δ` on `E`:
`G_δ(x) = Γ(δ/2)⁻¹ ∫₀^∞ t ^ (δ/2 - 1) e^{-t} K_{t / (4π²)}(x) dt`, where `K_t` is the heat kernel.
For `δ > 0` it is the kernel of the Bessel potential `J^{-δ}` with symbol
`(1 + ‖ξ‖²) ^ (-δ / 2)` (`TauCeti.fourier_besselKernel`); for `δ ≤ 0` its value carries no
meaning. -/
def besselKernel (δ : ℝ) (x : E) : ℝ :=
  (Gamma (δ / 2))⁻¹ *
    ∫ t in Ioi (0 : ℝ), t ^ (δ / 2 - 1) * exp (-t) * heatKernel (t / (4 * π ^ 2)) x

/-- The defining formula of the Bessel kernel. -/
theorem besselKernel_apply (δ : ℝ) (x : E) :
    besselKernel δ x = (Gamma (δ / 2))⁻¹ *
      ∫ t in Ioi (0 : ℝ), t ^ (δ / 2 - 1) * exp (-t) * heatKernel (t / (4 * π ^ 2)) x :=
  (rfl)

/-- The Bessel kernel is even. -/
@[simp]
theorem besselKernel_neg (δ : ℝ) (x : E) : besselKernel δ (-x) = besselKernel δ x := by
  simp [besselKernel_apply]

/-- The integrand `(t, x) ↦ t ^ (δ/2 - 1) e^{-t} K_{t / (4π²)}(x)` of the Bessel kernel. -/
private def integrand (δ : ℝ) (q : ℝ × E) : ℝ :=
  q.1 ^ (δ / 2 - 1) * exp (-q.1) * heatKernel (q.1 / (4 * π ^ 2)) q.2

/-- The Bessel kernel is the integral in `t` of its integrand. -/
private theorem besselKernel_eq_integral_integrand (δ : ℝ) (x : E) :
    besselKernel δ x = (Gamma (δ / 2))⁻¹ * ∫ t in Ioi (0 : ℝ), integrand δ (t, x) :=
  (rfl)

private theorem integrand_nonneg {δ t : ℝ} (ht : 0 < t) (x : E) : 0 ≤ integrand δ (t, x) :=
  mul_nonneg (by positivity) (heatKernel_pos (by positivity) x).le

/-- The Bessel kernel of positive order is nonnegative. -/
theorem besselKernel_nonneg {δ : ℝ} (hδ : 0 < δ) (x : E) : 0 ≤ besselKernel δ x := by
  rw [besselKernel_eq_integral_integrand]
  exact mul_nonneg (inv_nonneg.2 (Gamma_pos_of_pos (half_pos hδ)).le)
    (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ integrand_nonneg ht x)

private theorem measurable_integrand [MeasurableSpace E] [BorelSpace E] (δ : ℝ) :
    Measurable (integrand (E := E) δ) := by
  unfold integrand
  simp_rw [heatKernel_apply]
  fun_prop

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The integrand of the Bessel kernel is integrable on `(0, ∞) × E`: its integral in `x` is
`t ^ (δ/2 - 1) e^{-t}`, the integrand of `Γ(δ/2)`. -/
private theorem integrable_integrand {δ : ℝ} (hδ : 0 < δ) :
    Integrable (integrand (E := E) δ) ((volume.restrict (Ioi 0)).prod volume) := by
  rw [integrable_prod_iff (measurable_integrand (E := E) δ).aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    simpa only [integrand] using (integrable_heatKernel (E := E)
      (show 0 < t / (4 * π ^ 2) by positivity)).const_mul (t ^ (δ / 2 - 1) * exp (-t))
  · refine (GammaIntegral_convergent (half_pos hδ)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht : (0 : ℝ) < t := ht
    have hτ : 0 < t / (4 * π ^ 2) := by positivity
    simp_rw [integrand, norm_mul, norm_of_nonneg (heatKernel_pos hτ _).le, integral_const_mul,
      integral_heatKernel hτ, norm_of_nonneg (rpow_nonneg ht.le _),
      norm_of_nonneg (exp_pos _).le, mul_one, mul_comm]

/-- The Bessel kernel of positive order is integrable. -/
theorem integrable_besselKernel {δ : ℝ} (hδ : 0 < δ) : Integrable (besselKernel δ : E → ℝ) := by
  have h := (integrable_integrand (E := E) hδ).integral_prod_right
  exact (h.const_mul (Gamma (δ / 2))⁻¹).congr
    (.of_forall fun x ↦ (besselKernel_eq_integral_integrand δ x).symm)

/-- **The Bessel kernel has mass one.** -/
@[simp]
theorem integral_besselKernel {δ : ℝ} (hδ : 0 < δ) : ∫ x : E, besselKernel δ x = 1 := by
  simp_rw [besselKernel_eq_integral_integrand, integral_const_mul]
  rw [integral_integral_swap (f := fun x t ↦ integrand δ (t, x))
    (integrable_integrand hδ).swap]
  have h : ∀ t ∈ Ioi (0 : ℝ), ∫ x : E, integrand δ (t, x) = exp (-t) * t ^ (δ / 2 - 1) :=
    fun t (ht : 0 < t) ↦ by
      simp only [integrand]
      rw [integral_const_mul, integral_heatKernel (by positivity), mul_one, mul_comm]
  rw [setIntegral_congr_fun measurableSet_Ioi h, ← Gamma_eq_integral (half_pos hδ),
    inv_mul_cancel₀ (Gamma_pos_of_pos (half_pos hδ)).ne']

/-- **The Fourier transform of the Bessel kernel.** In Mathlib's normalization
`𝓕 f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`, `𝓕 G_δ(ξ) = (1 + ‖ξ‖²) ^ (-δ / 2)` for `δ > 0`: the Bessel
kernel is the kernel of the Bessel potential `J^{-δ}`. -/
theorem fourier_besselKernel {δ : ℝ} (hδ : 0 < δ) (ξ : E) :
    𝓕 (fun x : E ↦ (besselKernel δ x : ℂ)) ξ = ((1 + ‖ξ‖ ^ 2) ^ (-δ / 2) : ℝ) := by
  -- The integrand of the Fourier integral of `G_δ`, before integration in `t`.
  set Φ : E → ℝ → ℂ := fun x t ↦ (𝐞 (-⟪x, ξ⟫) : ℂ) * (integrand δ (t, x) : ℂ)
  have hΦ : Integrable (Function.uncurry Φ)
      ((volume : Measure E).prod (volume.restrict (Ioi 0))) := by
    refine ((integrable_integrand (E := E) hδ).swap.ofReal (𝕜 := ℂ)).mono ?_
      (.of_forall fun q ↦ by simp [Φ, Function.uncurry, Complex.norm_real, Prod.swap])
    exact ((by fun_prop : Continuous fun q : E × ℝ ↦ (𝐞 (-⟪q.1, ξ⟫) : ℂ)).aestronglyMeasurable).mul
      (Complex.measurable_ofReal.comp
        ((measurable_integrand δ).comp measurable_swap)).aestronglyMeasurable
  -- For fixed `t`, the integral in `x` is `t ^ (δ/2 - 1) e^{-t} 𝓕 K_{t / (4π²)}(ξ)`.
  have hinner : ∀ t ∈ Ioi (0 : ℝ),
      ∫ x, Φ x t = ((t ^ (δ / 2 - 1) * exp (-((1 + ‖ξ‖ ^ 2) * t)) : ℝ) : ℂ) := by
    intro t (ht : 0 < t)
    have hτ : 0 < t / (4 * π ^ 2) := by positivity
    have h : ∫ x, Φ x t = ((t ^ (δ / 2 - 1) * exp (-t) : ℝ) : ℂ) *
        𝓕 (fun x : E ↦ (heatKernel (t / (4 * π ^ 2)) x : ℂ)) ξ := by
      rw [Real.fourier_eq, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [Φ, integrand, Circle.smul_def, smul_eq_mul]
      push_cast
      ring
    rw [h, fourier_heatKernel hτ, ← Complex.ofReal_mul, mul_assoc, ← exp_add]
    congr 4
    field_simp
    ring
  calc 𝓕 (fun x : E ↦ (besselKernel δ x : ℂ)) ξ
      = ((Gamma (δ / 2))⁻¹ : ℝ) * ∫ x, ∫ t in Ioi 0, Φ x t := by
        rw [Real.fourier_eq, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        -- Move the constants and the character inside the integral in `t`.
        simp only [besselKernel_eq_integral_integrand, Circle.smul_def, smul_eq_mul,
          Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_const_mul, Φ]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        ring
    _ = ((Gamma (δ / 2))⁻¹ : ℝ) * ∫ t in Ioi 0, ∫ x, Φ x t := by
        rw [integral_integral_swap hΦ]
    _ = ((1 + ‖ξ‖ ^ 2) ^ (-δ / 2) : ℝ) := by
        rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_complex_ofReal,
          integral_rpow_mul_exp_neg_mul_Ioi (half_pos hδ) (by positivity), ← Complex.ofReal_mul]
        congr 1
        rw [one_div, inv_rpow (by positivity), ← rpow_neg (by positivity), mul_left_comm,
          inv_mul_cancel₀ (Gamma_pos_of_pos (half_pos hδ)).ne', mul_one, neg_div]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The heat kernel at time `t / (4π²)`: `K_{t / (4π²)}(x) = (t / π) ^ (-n/2) e^{-π² ‖x‖² / t}`. -/
private theorem heatKernel_div_four_mul_pi_sq {t : ℝ} (ht : 0 < t) (x : E) :
    heatKernel (t / (4 * π ^ 2)) x =
      (t / π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-((π * ‖x‖) ^ 2 / t)) := by
  rw [heatKernel_apply]
  congr 2
  · field_simp
  · field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For `t > 0` the integrand of the Bessel kernel is
`π ^ (n/2) e^{-t} t ^ ((δ - n)/2 - 1) e^{-π² ‖x‖² / t}`. -/
private theorem integrand_eq {δ t : ℝ} (ht : 0 < t) (x : E) :
    integrand δ (t, x) = π ^ ((Module.finrank ℝ E : ℝ) / 2) *
      (exp (-t) * t ^ ((δ - Module.finrank ℝ E) / 2 - 1)) * exp (-((π * ‖x‖) ^ 2 / t)) := by
  simp only [integrand]
  rw [heatKernel_div_four_mul_pi_sq ht, neg_div, div_rpow ht.le pi_pos.le, rpow_neg pi_pos.le,
    div_inv_eq_mul, show (δ - Module.finrank ℝ E) / 2 - 1 =
      (δ / 2 - 1) + -((Module.finrank ℝ E : ℝ) / 2) by ring, rpow_add ht]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Dropping the factor `e^{-t} ≤ 1`, the integrand of the Bessel kernel is at most
`π ^ (n/2) t ^ (-((n - δ)/2 + 1)) e^{-π² ‖x‖² / t}`. -/
private theorem integrand_le {δ : ℝ} {t : ℝ} (ht : 0 < t) (x : E) :
    integrand δ (t, x) ≤ π ^ ((Module.finrank ℝ E : ℝ) / 2) *
      (t ^ (-((Module.finrank ℝ E - δ) / 2 + 1)) * exp (-((π * ‖x‖) ^ 2 / t))) := by
  rw [integrand_eq ht]
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  rw [show -((n - δ) / 2 + 1) = (δ - n) / 2 - 1 by ring]
  calc π ^ (n / 2) * (exp (-t) * t ^ ((δ - n) / 2 - 1)) * exp (-((π * ‖x‖) ^ 2 / t))
      = exp (-t) * (π ^ (n / 2) * (t ^ ((δ - n) / 2 - 1) * exp (-((π * ‖x‖) ^ 2 / t)))) := by
        ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (exp_le_one_iff.2 (by linarith))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For each `t`, the integrand of the Bessel kernel is continuous in `x`. -/
private theorem continuous_integrand_right (δ t : ℝ) :
    Continuous fun x : E ↦ integrand δ (t, x) := by
  unfold integrand
  simp_rw [heatKernel_apply]
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The Bessel kernel is dominated by the Riesz kernel.** For `0 < δ < n`, where `n` is the
dimension of `E`, and `x ≠ 0`,
`G_δ(x) ≤ Γ((n - δ)/2) / Γ(δ/2) · π ^ (δ - n/2) · ‖x‖ ^ (δ - n)`. -/
theorem besselKernel_le_mul_norm_rpow {δ : ℝ} (hδ : 0 < δ)
    (hδn : δ < Module.finrank ℝ E) {x : E} (hx : x ≠ 0) :
    besselKernel δ x ≤ Gamma ((Module.finrank ℝ E - δ) / 2) / Gamma (δ / 2) *
      π ^ (δ - Module.finrank ℝ E / 2) * ‖x‖ ^ (δ - Module.finrank ℝ E) := by
  borelize E
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set a : ℝ := (n - δ) / 2
  have ha : 0 < a := by simp only [a]; linarith
  have hr : 0 < (π * ‖x‖) ^ 2 := by positivity
  -- Integrate the bound of `TauCeti.integrand_le` with Euler's integral in `1 / t`.
  have hdom := (integrableOn_rpow_mul_exp_neg_div_Ioi ha hr).const_mul (π ^ (n / 2))
  have hle : ∫ t in Ioi (0 : ℝ), integrand δ (t, x) ≤
      ∫ t in Ioi (0 : ℝ), π ^ (n / 2) * (t ^ (-(a + 1)) * exp (-((π * ‖x‖) ^ 2 / t))) := by
    refine setIntegral_mono_on ?_ hdom measurableSet_Ioi fun t (ht : 0 < t) ↦ integrand_le ht x
    refine hdom.mono' ((measurable_integrand (E := E) δ).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_of_nonneg (integrand_nonneg ht x)]
    exact integrand_le ht x
  rw [besselKernel_eq_integral_integrand]
  calc (Gamma (δ / 2))⁻¹ * ∫ t in Ioi (0 : ℝ), integrand δ (t, x)
      ≤ (Gamma (δ / 2))⁻¹ * ∫ t in Ioi (0 : ℝ),
          π ^ (n / 2) * (t ^ (-(a + 1)) * exp (-((π * ‖x‖) ^ 2 / t))) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (Gamma_pos_of_pos (half_pos hδ)).le)
    _ = Gamma a / Gamma (δ / 2) * π ^ (δ - n / 2) * ‖x‖ ^ (δ - n) := by
        -- Euler's integral is `((π ‖x‖)²)^(-a) Γ(a)`, and `-2a = δ - n`.
        have he : (2 : ℝ) * -a = δ - n := by
          simp only [a]
          ring
        have hpow : (1 / (π * ‖x‖) ^ 2) ^ a = π ^ (δ - n) * ‖x‖ ^ (δ - n) := by
          rw [one_div, inv_rpow hr.le, ← rpow_neg hr.le, ← rpow_two, ← rpow_mul (by positivity),
            he, mul_rpow pi_pos.le (norm_nonneg _)]
        rw [integral_const_mul, integral_rpow_mul_exp_neg_div_Ioi ha hr, hpow,
          show δ - n / 2 = n / 2 + (δ - n) by ring, rpow_add pi_pos]
        field_simp

open Module in
open scoped ENNReal in
/-- **The Bessel kernel lies in `L^q`** for `0 < δ < n`, `1 ≤ q < ∞` and `(n - δ) q < n`, where `n`
is the dimension of `E`: near the origin it is dominated by the Riesz kernel `‖x‖ ^ (δ - n)`,
and away from it it is bounded and integrable. -/
theorem memLp_besselKernel {δ : ℝ} (hδ : 0 < δ) (hδn : δ < finrank ℝ E) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hq_top : q ≠ ∞) (hδq : (finrank ℝ E - δ) * q.toReal < finrank ℝ E) :
    MemLp (besselKernel δ : E → ℝ) q volume := by
  have hd : 1 ≤ finrank ℝ E := Nat.one_le_iff_ne_zero.2 (Nat.cast_pos.1 (hδ.trans hδn)).ne'
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hd
  set c : ℝ := Gamma ((finrank ℝ E - δ) / 2) / Gamma (δ / 2) * π ^ (δ - finrank ℝ E / 2)
  have hc : 0 ≤ c := by
    have := Gamma_pos_of_pos (by linarith : 0 < (finrank ℝ E - δ) / 2)
    have := Gamma_pos_of_pos (half_pos hδ)
    positivity
  set r := q.toReal
  have hr : 1 ≤ r := by
    simpa using ENNReal.toReal_mono hq_top hq
  have hG := integrable_besselKernel (E := E) hδ
  have hmeas : AEStronglyMeasurable (fun x : E ↦ ‖besselKernel δ x‖ ^ r) volume :=
    (hG.aestronglyMeasurable.aemeasurable.norm.pow_const r).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hG.aestronglyMeasurable (zero_lt_one.trans_le hq).ne' hq_top,
    ← integrableOn_univ, ← union_compl_self (Metric.ball (0 : E) 1)]
  refine IntegrableOn.union ?_ ?_
  · -- Near the origin, `G_δ ^ r ≤ c ^ r ‖x‖ ^ (-(n - δ) r)`, integrable since `(n - δ) r < n`.
    refine integrableOn_ball_of_norm_le_rpow (C := c ^ r) hd hδq ?_ hmeas
    have hne : ∀ᵐ x : E ∂volume, x ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
    filter_upwards [ae_restrict_of_ae hne] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖besselKernel δ x‖ ^ r ≤ (c * ‖x‖ ^ (δ - finrank ℝ E)) ^ r := by
          refine rpow_le_rpow (norm_nonneg _) ?_ (by linarith)
          rw [Real.norm_of_nonneg (besselKernel_nonneg hδ x)]
          exact besselKernel_le_mul_norm_rpow hδ hδn hx
      _ = c ^ r * ‖x‖ ^ (-((finrank ℝ E - δ) * r)) := by
          rw [mul_rpow hc (by positivity), ← rpow_mul (norm_nonneg _)]
          ring_nf
  · -- Away from the origin `G_δ ≤ c`, so `G_δ ^ r ≤ c ^ (r - 1) G_δ`.
    refine Integrable.mono' (hG.const_mul (c ^ (r - 1))).integrableOn hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have h1 : 1 ≤ ‖x‖ := by simpa using hx
    have hG0 := besselKernel_nonneg hδ x
    have hGc : besselKernel δ x ≤ c :=
      (besselKernel_le_mul_norm_rpow hδ hδn (norm_pos_iff.1 (zero_lt_one.trans_le h1))).trans
        (mul_le_of_le_one_right hc (rpow_le_one_of_one_le_of_nonpos h1 (by linarith)))
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hG0]
    calc besselKernel δ x ^ r = besselKernel δ x ^ (r - 1) * besselKernel δ x := by
          rw [← rpow_add_one' hG0 (by linarith), sub_add_cancel]
      _ ≤ c ^ (r - 1) * besselKernel δ x :=
          mul_le_mul_of_nonneg_right (rpow_le_rpow hG0 hGc (by linarith)) hG0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The Bessel kernel is continuous above the dimension.** For `δ > n`, where `n` is the
dimension of `E`, the Bessel kernel `G_δ` is a continuous function on `E`. -/
theorem continuous_besselKernel {δ : ℝ} (hδ : (Module.finrank ℝ E : ℝ) < δ) :
    Continuous (besselKernel δ : E → ℝ) := by
  borelize E
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hmeas : ∀ x : E, Measurable fun t ↦ integrand δ (t, x) := fun x ↦
    (measurable_integrand δ).comp (measurable_id.prodMk measurable_const)
  -- Since `K_t(x) ≤ K_t(0)`, the integrand at the origin dominates; it is
  -- `π ^ (n/2) e^{-t} t ^ ((δ - n)/2 - 1)`, the integrand of `Γ((δ - n)/2)`.
  have hbound : IntegrableOn (fun t ↦ integrand δ (t, (0 : E))) (Ioi 0) := by
    have hΓ : IntegrableOn (fun t ↦ π ^ (n / 2) * (exp (-t) * t ^ ((δ - n) / 2 - 1))) (Ioi 0) :=
      (GammaIntegral_convergent (show 0 < (δ - n) / 2 by linarith)).const_mul _
    exact hΓ.congr_fun (fun t (ht : 0 < t) ↦ by simp [integrand_eq ht, n]) measurableSet_Ioi
  have hcont : Continuous fun x : E ↦ ∫ t in Ioi (0 : ℝ), integrand δ (t, x) := by
    refine continuous_of_dominated (fun x ↦ (hmeas x).aestronglyMeasurable) (fun x ↦ ?_)
      hbound (.of_forall (continuous_integrand_right δ))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_of_nonneg (integrand_nonneg ht x)]
    simp only [integrand]
    gcongr
    exact heatKernel_le_heatKernel_of_norm_le (by positivity) (by simp)
  exact (continuous_const.mul hcont).congr fun x ↦ (besselKernel_eq_integral_integrand δ x).symm

/-! ### The Bessel kernel of order two on the line -/

/-- **The Bessel kernel of order two on the line** is the two-sided exponential
`G₂(x) = π e^{-2π|x|}`: in Mathlib's normalization of the Fourier transform, convolution with it
is the inverse Bessel potential `J^{-2}`, the Fourier multiplier with symbol `(1 + ξ²)⁻¹`. -/
theorem besselKernel_two_eq_pi_mul_exp (x : ℝ) :
    besselKernel 2 x = π * exp (-(2 * π * |x|)) := by
  have h2π : 0 < 2 * π := by positivity
  set g : ℝ → ℂ := fun y ↦ ((π * exp (-(2 * π * |y|)) : ℝ) : ℂ)
  -- Both functions are integrable with Fourier transform `(1 + ξ²)⁻¹`.
  have hF : 𝓕 (fun y : ℝ ↦ (besselKernel 2 y : ℂ)) = 𝓕 g := by
    funext ξ
    have hg : 𝓕 g ξ = π * 𝓕 (fun y : ℝ ↦ (exp (-(2 * π * |y|)) : ℂ)) ξ := by
      simp only [g, Real.fourier_eq, Complex.ofReal_mul]
      simp_rw [← mul_smul_comm]
      exact integral_const_mul _ _
    rw [hg, fourier_besselKernel two_pos, fourier_exp_neg_mul_abs h2π, ← Complex.ofReal_mul,
      Real.norm_eq_abs, sq_abs, show -(2 : ℝ) / 2 = -1 by norm_num, rpow_neg_one]
    congr 1
    field_simp
  have hae := (integrable_besselKernel (E := ℝ) two_pos).ofReal.ae_eq_of_fourier_eq
    (((integrable_exp_neg_mul_abs h2π).const_mul π).ofReal) hF
  have hcont : Continuous fun y : ℝ ↦ (besselKernel 2 y : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_besselKernel (by norm_num))
  exact Complex.ofReal_injective (congrFun ((hcont.ae_eq_iff_eq volume (by fun_prop)).1 hae) x)

/-! ### The kernel of the derivative of `J^{-2}` on the line -/

/-- The kernel `K_m(y) = -2π² m sign(y) e^{-2π|y|}` of `∂_m J^{-2}` on the line: off the origin,
the derivative in direction `m` of the Bessel kernel `G₂(y) = π e^{-2π|y|}`
(`TauCeti.besselKernel_two_eq_pi_mul_exp`). -/
def lineDerivBesselKernelTwo (m : ℝ) : ℝ → ℂ :=
  fun y ↦ ((-(2 * π ^ 2 * m) * (Real.sign y * Real.exp (-(2 * π * |y|))) : ℝ) : ℂ)

/-- The values of `TauCeti.lineDerivBesselKernelTwo m`. -/
@[simp]
theorem lineDerivBesselKernelTwo_apply (m y : ℝ) :
    lineDerivBesselKernelTwo m y =
      ((-(2 * π ^ 2 * m) * (Real.sign y * Real.exp (-(2 * π * |y|))) : ℝ) : ℂ) := by
  rw [lineDerivBesselKernelTwo]

/-- The Fourier transform of `TauCeti.lineDerivBesselKernelTwo m` is the symbol
`2πi m ξ (1 + ξ²)⁻¹` of `∂_m J^{-2}` on the line. -/
theorem fourier_lineDerivBesselKernelTwo (m : ℝ) :
    𝓕 (lineDerivBesselKernelTwo m) =
      (2 * π * Complex.I) • ((fun x : ℝ ↦ (((1 + ‖x‖ ^ 2) ^ ((-2 : ℝ) / 2) : ℝ) : ℂ)) *
        fun x : ℝ ↦ ((inner ℝ x m : ℝ) : ℂ)) := by
  funext ξ
  have h2π : 0 < 2 * π := by positivity
  -- The kernel is a constant multiple of the odd two-sided exponential of rate `2π`.
  have hK : lineDerivBesselKernelTwo m = ((-(2 * π ^ 2 * m) : ℝ) : ℂ) •
      fun y : ℝ ↦ ((Real.sign y * Real.exp (-(2 * π * |y|)) : ℝ) : ℂ) := by
    funext y
    rw [lineDerivBesselKernelTwo_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  -- Evaluate the Fourier transform through that of the odd two-sided exponential.
  have hF : 𝓕 (lineDerivBesselKernelTwo m) ξ = ((-(2 * π ^ 2 * m) : ℝ) : ℂ) *
      (-((4 * π * ξ / ((2 * π) ^ 2 + (2 * π * ξ) ^ 2) : ℝ) : ℂ) * Complex.I) := by
    rw [hK, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
      fourier_sign_mul_exp_neg_mul_abs h2π]
  -- Normalize the symbol `2πi m ξ (1 + ξ²)⁻¹`.
  have hden : (2 * π) ^ 2 + (2 * π * ξ) ^ 2 = (2 * π) ^ 2 * (1 + ξ ^ 2) := by ring
  have hexp : (-2 : ℝ) / 2 = -1 := neg_div_self two_ne_zero
  simp only [hF, hden, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Real.inner_apply,
    Real.norm_eq_abs, sq_abs, hexp, Real.rpow_neg_one]
  push_cast
  field_simp
  ring

/-- `TauCeti.lineDerivBesselKernelTwo m` is integrable. -/
theorem integrable_lineDerivBesselKernelTwo (m : ℝ) : Integrable (lineDerivBesselKernelTwo m) :=
  ((integrable_sign_mul_exp_neg_mul_abs (by positivity : (0 : ℝ) < 2 * π)).const_mul
    (-(2 * π ^ 2 * m))).ofReal (𝕜 := ℂ)

/-- The `L¹` norm of `TauCeti.lineDerivBesselKernelTwo m` is at most `2π |m|`: `|sign| ≤ 1` and
`∫ e^{-2π|y|} dy = 1/π`. -/
theorem eLpNorm_lineDerivBesselKernelTwo_one_le (m : ℝ) :
    eLpNorm (lineDerivBesselKernelTwo m) 1 volume ≤ ENNReal.ofReal (2 * π * |m|) := by
  have h2π : 0 < 2 * π := by positivity
  have hbound : ∀ y : ℝ,
      ‖lineDerivBesselKernelTwo m y‖ ≤ 2 * π ^ 2 * |m| * Real.exp (-(2 * π * |y|)) := fun y ↦ by
    rw [lineDerivBesselKernelTwo_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π ^ 2),
      abs_of_pos (Real.exp_pos _)]
    gcongr
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sign_le_one y)
  have hint : Integrable fun y : ℝ ↦ 2 * π ^ 2 * |m| * Real.exp (-(2 * π * |y|)) :=
    (integrable_exp_neg_mul_abs h2π).const_mul _
  have hnn : ∀ y : ℝ, ‖2 * π ^ 2 * |m| * Real.exp (-(2 * π * |y|))‖ =
      2 * π ^ 2 * |m| * Real.exp (-(2 * π * |y|)) := fun y ↦
    Real.norm_of_nonneg (by positivity)
  refine (eLpNorm_mono_real (integrable_lineDerivBesselKernelTwo m).aestronglyMeasurable
    hbound).trans_eq ?_
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint]
  congr 1
  simp_rw [hnn]
  rw [integral_const_mul, integral_exp_neg_mul_abs h2π]
  field_simp

end TauCeti
