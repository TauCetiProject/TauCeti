/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.Basic
public import TauCeti.Analysis.SpecialFunctions.Appell.PrincipalDomains
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Basic
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Beta.Holomorphy
import TauCeti.RingTheory.Binomial

/-!
# Euler's integral for Appell's `F₁`

Euler's integral for Appell's first function (DLMF 16.15.1; Matsumoto, Thm. 3.4.1), normalized
by `Γ(α) Γ(γ - α)` so that it represents the regularized function `𝐅₁ = F₁ / Γ(γ)`, is

```text
E₁(α; β, β′; γ; x, y)
    = (Γ(α) Γ(γ − α))⁻¹ ∫₀¹ u^{α−1} (1 − u)^{γ−α−1} (1 − xu)^{−β} (1 − yu)^{−β′} du
```

with principal powers. For `0 < re α < re γ` the endpoint singularities are those of the Beta
integral, and when `1 - x` and `1 - y` lie in the cut plane `slitPlane`, so do `1 - x u` and
`1 - y u` for every `u ∈ [0, 1]`, since `slitPlane` is star-shaped about `1`. This file shows
that `E₁` is analytic there, jointly in the four parameters and the two variables, and that on
the bidisc `max(‖x‖, ‖y‖) < 1` it is the sum of the regularized Appell double series
`∑_{m,n} (α)_{m+n} (β)ₘ (β′)ₙ / (Γ(γ + m + n) m! n!) xᵐ yⁿ`. It is thus an analytic continuation
of that series to the principal domain `Complex.appellDomain1` throughout `0 < re α < re γ`.

The integral is defined at all parameters and variables, but it represents the series only in
that region.

## Main definitions

* `Complex.appellF1EulerIntegral`: the normalized integral `E₁`.

## Main results

* `Complex.intervalIntegrable_appellF1EulerIntegrand`: the integrand is integrable on `[0, 1]`
  when `0 < re α < re γ` and `(x, y) ∈ appellDomain1`.
* `Complex.analyticOnNhd_appellF1EulerIntegral_joint`: `E₁` is analytic in the parameters and
  variables jointly, on `0 < re α < re γ`, `(x, y) ∈ appellDomain1`.
* `Complex.analyticOnNhd_appellF1EulerIntegral`: for fixed parameters with `0 < re α < re γ`,
  `E₁` is analytic in `(x, y)` on `appellDomain1`.
* `Complex.hasSum_appellF1EulerIntegral`: for `0 < re α < re γ`, `E₁` is the sum of the
  regularized Appell series `∑ appellF1Coeff α β β′ γ m n xᵐ yⁿ` on the bidisc.
* `Complex.appellF1EulerIntegral_zero_right`, `Complex.appellF1EulerIntegral_param_zero_right`: on
  the axis `y = 0`, and at `β′ = 0`, `E₁` is Euler's integral `Complex.eulerIntegral β α γ x` of
  the Gauss function.
* `Complex.appellF1EulerIntegral_zero_left`, `Complex.appellF1EulerIntegral_param_zero_left`: on
  the axis `x = 0`, and at `β = 0`, `E₁` is `Complex.eulerIntegral β′ α γ y`.
* `Complex.appellF1EulerIntegral_swap`: `E₁` is symmetric under `(β, x) ↔ (β′, y)`.

## Implementation notes

The holomorphy is `Complex.analyticOnNhd_integral_betaIntegrand_mul`, the holomorphy in
parameters of Beta-weighted integrals, applied to the kernel `(1 − xu)^{−β} (1 − yu)^{−β′}`; it is
shared with the Gauss function's `Complex.analyticOnNhd_integral_eulerIntegrand_joint`, and that
argument is adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Hypergeometric/ParameterHolomorphy.lean`. The series expansion multiplies the binomial
series of the two powers and integrates the resulting double series in powers of `u` term by
term against the Beta weight, `Complex.hasSum_inv_Gamma_mul_integral_of_hasSum_mul_pow` over
`ℕ × ℕ`.

## References

* NIST *Digital Library of Mathematical Functions*, Release 1.2.8, 16.15.1,
  <https://dlmf.nist.gov/16.15>.
* K. Matsumoto, Appell and Lauricella hypergeometric functions, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020, Thm. 3.4.1.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Complex

/-- Euler's integral for Appell's `F₁`,
`(Γ(α) Γ(γ − α))⁻¹ ∫₀¹ u^{α−1} (1 − u)^{γ−α−1} (1 − x u)^{−β} (1 − y u)^{−β′} du` with principal
powers. For `0 < re α < re γ` it is analytic on `appellDomain1` and is the sum of the regularized
Appell series of `𝐅₁(α; β, β′; γ; x, y)` on the bidisc; elsewhere it is only the totalized
integral. -/
def appellF1EulerIntegral (a b b' c x y : ℂ) : ℂ :=
  (Gamma a * Gamma (c - a))⁻¹ *
    ∫ u : ℝ in 0..1, (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (c - a - 1) *
      ((1 - x * u) ^ (-b) * (1 - y * u) ^ (-b'))

theorem appellF1EulerIntegral_def (a b b' c x y : ℂ) :
    appellF1EulerIntegral a b b' c x y =
      (Gamma a * Gamma (c - a))⁻¹ *
        ∫ u : ℝ in 0..1, (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (c - a - 1) *
          ((1 - x * u) ^ (-b) * (1 - y * u) ^ (-b')) := (rfl)

/-- Euler's integral for `F₁` is symmetric under the exchange `(β, x) ↔ (β′, y)`. -/
theorem appellF1EulerIntegral_swap (a b b' c x y : ℂ) :
    appellF1EulerIntegral a b' b c y x = appellF1EulerIntegral a b b' c x y := by
  simp only [appellF1EulerIntegral_def, mul_comm ((1 - y * _) ^ (-b'))]

/-- On the axis `y = 0`, Euler's integral for `F₁` is Euler's integral for the Gauss function
`𝐅(β, α; γ; x)`. -/
@[simp]
theorem appellF1EulerIntegral_zero_right (a b b' c x : ℂ) :
    appellF1EulerIntegral a b b' c x 0 = eulerIntegral b a c x := by
  simp only [appellF1EulerIntegral_def, eulerIntegral_def, zero_mul, sub_zero, one_cpow, mul_one]

/-- At `β′ = 0`, Euler's integral for `F₁` is Euler's integral for the Gauss function
`𝐅(β, α; γ; x)`, for every `y`. -/
@[simp]
theorem appellF1EulerIntegral_param_zero_right (a b c x y : ℂ) :
    appellF1EulerIntegral a b 0 c x y = eulerIntegral b a c x := by
  simp only [appellF1EulerIntegral_def, eulerIntegral_def, neg_zero, cpow_zero, mul_one]

/-- On the axis `x = 0`, Euler's integral for `F₁` is Euler's integral for the Gauss function
`𝐅(β′, α; γ; y)`. -/
@[simp]
theorem appellF1EulerIntegral_zero_left (a b b' c y : ℂ) :
    appellF1EulerIntegral a b b' c 0 y = eulerIntegral b' a c y := by
  rw [← appellF1EulerIntegral_swap, appellF1EulerIntegral_zero_right]

/-- At `β = 0`, Euler's integral for `F₁` is Euler's integral for the Gauss function
`𝐅(β′, α; γ; y)`, for every `x`. -/
@[simp]
theorem appellF1EulerIntegral_param_zero_left (a b' c x y : ℂ) :
    appellF1EulerIntegral a 0 b' c x y = eulerIntegral b' a c y := by
  rw [← appellF1EulerIntegral_swap, appellF1EulerIntegral_param_zero_right]

/-- The integrand of Euler's integral for `F₁` is integrable on `[0, 1]` when `0 < re α < re γ`
and `(x, y) ∈ appellDomain1`. -/
theorem intervalIntegrable_appellF1EulerIntegrand (b b' : ℂ) {a c x y : ℂ} (ha : 0 < a.re)
    (hac : a.re < c.re) (hxy : (x, y) ∈ appellDomain1) :
    IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (c - a - 1) *
      ((1 - x * u) ^ (-b) * (1 - y * u) ^ (-b'))) volume 0 1 := by
  obtain ⟨hx, hy⟩ := mem_appellDomain1.1 hxy
  refine (betaIntegral_convergent ha (by simpa using sub_pos.mpr hac)).mul_continuousOn ?_
  rw [uIcc_of_le zero_le_one]
  exact fun u hu => (continuousOn_eulerKernel b hx u hu).mul (continuousOn_eulerKernel b' hy u hu)

/-- **Joint holomorphy of Euler's integral for `F₁`.** The map
`(α, β, β′, γ, x, y) ↦ E₁(α; β, β′; γ; x, y)`, with the parameters `q.1 0`, …, `q.1 3` and the
variables `q.2`, is analytic on the region `0 < re α < re γ`, `(x, y) ∈ appellDomain1`. -/
theorem analyticOnNhd_appellF1EulerIntegral_joint :
    AnalyticOnNhd ℂ (fun q : (Fin 4 → ℂ) × (ℂ × ℂ) ↦
        appellF1EulerIntegral (q.1 0) (q.1 1) (q.1 2) (q.1 3) q.2.1 q.2.2)
      {q | 0 < (q.1 0).re ∧ (q.1 0).re < (q.1 3).re ∧ q.2 ∈ appellDomain1} := by
  have hG : Differentiable ℂ fun q : (Fin 4 → ℂ) × (ℂ × ℂ) ↦
      (Gamma (q.1 0) * Gamma (q.1 3 - q.1 0))⁻¹ := by
    simp only [mul_inv]
    exact (differentiable_one_div_Gamma.comp (by fun_prop)).mul
      (differentiable_one_div_Gamma.comp (by fun_prop))
  simp only [appellF1EulerIntegral_def]
  refine ((hG.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ).mono
    (subset_univ _)).mul ?_
  refine analyticOnNhd_integral_betaIntegrand_mul
    (b := fun q : (Fin 4 → ℂ) × (ℂ × ℂ) ↦ q.1 0) (c := fun q ↦ q.1 3)
    (K := fun q u ↦ (1 - q.2.1 * u) ^ (-q.1 1) * (1 - q.2.2 * u) ^ (-q.1 2))
    (U := Prod.snd ⁻¹' appellDomain1) (by fun_prop) (by fun_prop)
    (isOpen_appellDomain1.preimage continuous_snd) ?_ ?_
  · refine continuousOn_of_forall_continuousAt fun p hp ↦ ?_
    obtain ⟨hx, hy⟩ := mem_appellDomain1.1 hp.2
    refine ContinuousAt.mul ?_ ?_
    · exact ContinuousAt.cpow (by fun_prop) (by fun_prop) (one_sub_mul_ofReal_mem_slitPlane hx hp.1)
    · exact ContinuousAt.cpow (by fun_prop) (by fun_prop) (one_sub_mul_ofReal_mem_slitPlane hy hp.1)
  · intro u hu q hq
    obtain ⟨hx, hy⟩ := mem_appellDomain1.1 hq
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.mul ?_ ?_)
    · exact DifferentiableAt.cpow (by fun_prop) (by fun_prop)
        (one_sub_mul_ofReal_mem_slitPlane hx (Ioo_subset_Icc_self hu))
    · exact DifferentiableAt.cpow (by fun_prop) (by fun_prop)
        (one_sub_mul_ofReal_mem_slitPlane hy (Ioo_subset_Icc_self hu))

/-- For fixed parameters with `0 < re α < re γ`, Euler's integral for `F₁` is analytic in
`(x, y)` on the principal domain `appellDomain1`. -/
theorem analyticOnNhd_appellF1EulerIntegral (b b' : ℂ) {a c : ℂ} (ha : 0 < a.re)
    (hac : a.re < c.re) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ appellF1EulerIntegral a b b' c p.1 p.2) appellDomain1 := by
  have h := analyticOnNhd_appellF1EulerIntegral_joint.comp
    (f := fun p : ℂ × ℂ ↦ (![a, b, b', c], p)) (analyticOnNhd_const.prod analyticOnNhd_id)
    fun p hp ↦ ⟨ha, hac, hp⟩
  simpa [Function.comp_def] using h

/-- For `u ∈ (0, 1]` and `(x, y)` in the bidisc, the kernel `(1 - x u)^{-β} (1 - y u)^{-β′}` of
Euler's integral for `F₁` is the product of the binomial series of its two factors, a double
series in `x`, `y` whose term of index `(m, n)` carries `u ^ (m + n)`. -/
private theorem hasSum_appellF1EulerKernel (b b' : ℂ) {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    HasSum (fun p : ℕ × ℕ => Ring.multichoose b p.1 * x ^ p.1 *
        (Ring.multichoose b' p.2 * y ^ p.2) * ((1 : ℂ) * u) ^ (p.1 + p.2))
      ((1 - x * u) ^ (-b) * (1 - y * u) ^ (-b')) := by
  have hu1 : ‖(u : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_of_nonneg hu.1.le]; exact hu.2
  have hxu : ‖x * u‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg (u : ℂ)]
  have hyu : ‖y * u‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg y, norm_nonneg (u : ℂ)]
  have hX := TauCeti.hasSum_multichoose_mul_pow_cpow_neg_of_norm_lt_one (r := b) hxu
  have hY := TauCeti.hasSum_multichoose_mul_pow_cpow_neg_of_norm_lt_one (r := b') hyu
  refine (hX.mul hY (summable_mul_of_summable_norm hX.summable.norm hY.summable.norm)).congr_fun
    fun p => ?_
  ring

/-- **Euler's integral for `F₁` is the Appell series.** For `0 < re α < re γ` and `(x, y)` in the
bidisc `max(‖x‖, ‖y‖) < 1`, the regularized Appell series
`∑_{m,n} (α)_{m+n} (β)ₘ (β′)ₙ / (Γ(γ + m + n) m! n!) xᵐ yⁿ` sums to `E₁(α; β, β′; γ; x, y)`
(DLMF 16.15.1). -/
theorem hasSum_appellF1EulerIntegral (b b' : ℂ) {a c x y : ℂ} (ha : 0 < a.re)
    (hac : a.re < c.re) (hxy : (x, y) ∈ appellBidisc) :
    HasSum (fun p : ℕ × ℕ => appellF1Coeff a b b' c p.1 p.2 * x ^ p.1 * y ^ p.2)
      (appellF1EulerIntegral a b b' c x y) := by
  obtain ⟨hx, hy⟩ := mem_appellBidisc.1 hxy
  -- The coefficient of `u ^ (m + n)` in the product of the two binomial series.
  set d : ℕ × ℕ → ℂ := fun p =>
    Ring.multichoose b p.1 * x ^ p.1 * (Ring.multichoose b' p.2 * y ^ p.2)
  have hd : Summable fun p => ‖d p‖ * ‖(1 : ℂ)‖ ^ (p.1 + p.2) := by
    have hX := (TauCeti.hasSum_multichoose_mul_pow_cpow_neg_of_norm_lt_one (r := b) hx).summable
    have hY := (TauCeti.hasSum_multichoose_mul_pow_cpow_neg_of_norm_lt_one (r := b') hy).summable
    simpa only [norm_one, one_pow, mul_one] using hX.norm.mul_norm hY.norm
  -- Integrate the double series of the kernel, in powers `(1 * u) ^ (m + n)`, term by term
  -- against the Beta weight.
  have h := hasSum_inv_Gamma_mul_integral_of_hasSum_mul_pow ha hac hd
    fun u hu => hasSum_appellF1EulerKernel b b' hx hy hu
  rw [appellF1EulerIntegral_def]
  refine h.congr_fun fun p => ?_
  simp only [d, appellF1Coeff_def,
    TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer, one_pow, mul_one]
  ring

end Complex
