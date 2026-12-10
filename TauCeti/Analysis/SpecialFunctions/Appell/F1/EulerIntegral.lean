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
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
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
* `Complex.appellF1EulerIntegral_zero`, `Complex.appellF1EulerIntegral_zero_right`: on the axis
  `y = 0`, and at `β′ = 0`, `E₁` is Euler's integral `Complex.eulerIntegral β α γ x` of the Gauss
  function.
* `Complex.appellF1EulerIntegral_swap`: `E₁` is symmetric under `(β, x) ↔ (β′, y)`.

## Implementation notes

The holomorphy follows `Complex.analyticOnNhd_integral_eulerIntegrand_joint` for the Gauss
function: near a point of the region the integrand is dominated by a Beta integrand times a bound
for the two powers on a compact neighbourhood, and `TauCeti.analyticOnNhd_integral_of_dominated`
applies. The series expansion multiplies the binomial series of the two powers and integrates
the resulting double series term by term against the Beta weight, by dominated convergence over
`ℕ × ℕ`; each term is a moment of the Beta weight, `Complex.inv_Gamma_mul_integral_mul_pow`.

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
theorem appellF1EulerIntegral_zero (a b b' c x : ℂ) :
    appellF1EulerIntegral a b b' c x 0 = eulerIntegral b a c x := by
  simp only [appellF1EulerIntegral_def, eulerIntegral_def, zero_mul, sub_zero, one_cpow, mul_one]

/-- At `β′ = 0`, Euler's integral for `F₁` is Euler's integral for the Gauss function
`𝐅(β, α; γ; x)`, for every `y`. -/
@[simp]
theorem appellF1EulerIntegral_zero_right (a b c x y : ℂ) :
    appellF1EulerIntegral a b 0 c x y = eulerIntegral b a c x := by
  simp only [appellF1EulerIntegral_def, eulerIntegral_def, neg_zero, cpow_zero, mul_one]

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

/-- Near a point of the region `0 < re α < re γ`, `(x, y) ∈ appellDomain1`, the integrand of
Euler's integral for `F₁` is bounded for `u ∈ (0, 1)`, uniformly in the parameters and
variables, by an integrable function of `u`. The parameters `(α, β, β′, γ)` are `q.1 0`, …,
`q.1 3` and the variables `(x, y)` are `q.2`. -/
private theorem exists_bound_appellF1EulerIntegrand {q₀ : (Fin 4 → ℂ) × (ℂ × ℂ)}
    (ha : 0 < (q₀.1 0).re) (hac : (q₀.1 0).re < (q₀.1 3).re) (hxy : q₀.2 ∈ appellDomain1) :
    ∃ N ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound (volume.restrict (Ioo 0 1)) ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, ∀ q ∈ N, ‖(u : ℂ) ^ (q.1 0 - 1) * (1 - (u : ℂ)) ^ (q.1 3 - q.1 0 - 1) *
        ((1 - q.2.1 * u) ^ (-q.1 1) * (1 - q.2.2 * u) ^ (-q.1 2))‖ ≤ bound u := by
  -- A closed ball around `q₀` on which `(x, y)` stays in `appellDomain1`.
  obtain ⟨ε, hε, hεq⟩ := Metric.isOpen_iff.mp
    (isOpen_appellDomain1.preimage continuous_snd) q₀ hxy
  have hρ : closedBall q₀ (ε / 2) ⊆ Prod.snd ⁻¹' appellDomain1 :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεq
  -- The two powers are bounded on the compact set `[0, 1] × closedBall q₀ (ε / 2)`.
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall q₀ (ε / 2))).exists_bound_of_continuousOn
    (f := fun p : ℝ × ((Fin 4 → ℂ) × (ℂ × ℂ)) ↦
      (1 - p.2.2.1 * p.1) ^ (-p.2.1 1) * (1 - p.2.2.2 * p.1) ^ (-p.2.1 2)) <| by
      refine continuousOn_of_forall_continuousAt fun p hp ↦ ?_
      obtain ⟨hx, hy⟩ := mem_appellDomain1.1 (hρ hp.2)
      refine ContinuousAt.mul ?_ ?_
      · exact ContinuousAt.cpow (by fun_prop) (by fun_prop)
          (one_sub_mul_ofReal_mem_slitPlane hx hp.1)
      · exact ContinuousAt.cpow (by fun_prop) (by fun_prop)
          (one_sub_mul_ofReal_mem_slitPlane hy hp.1)
  set β := (q₀.1 0).re / 2
  set γ := (q₀.1 3 - q₀.1 0).re / 2
  have hβ : 0 < β := half_pos ha
  have hγ : 0 < γ := half_pos (by simpa using sub_pos.mpr hac)
  -- Lower exponents bound complex powers of numbers in `(0, 1)`.
  have hpow {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {w : ℂ} {δ : ℝ} (hw : δ ≤ w.re) :
      ‖(t : ℂ) ^ (w - 1)‖ ≤ ‖(t : ℂ) ^ ((δ : ℂ) - 1)‖ := by
    rw [norm_cpow_eq_rpow_re_of_pos ht.1, norm_cpow_eq_rpow_re_of_pos ht.1]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by simpa using hw)
  refine ⟨{q | β ≤ (q.1 0).re ∧ γ ≤ (q.1 3 - q.1 0).re ∧ q ∈ closedBall q₀ (ε / 2)}, ?_,
    fun u ↦ ‖(u : ℂ) ^ ((β : ℂ) - 1) * (1 - (u : ℂ)) ^ ((γ : ℂ) - 1)‖ * C, ?_, ?_⟩
  · have h1 : ∀ᶠ q : (Fin 4 → ℂ) × (ℂ × ℂ) in 𝓝 q₀, β < (q.1 0).re :=
      ((by fun_prop : Continuous fun q : (Fin 4 → ℂ) × (ℂ × ℂ) ↦ (q.1 0).re).tendsto
        _).eventually_const_lt (half_lt_self ha)
    have h2 : ∀ᶠ q : (Fin 4 → ℂ) × (ℂ × ℂ) in 𝓝 q₀, γ < (q.1 3 - q.1 0).re :=
      ((by fun_prop : Continuous fun q : (Fin 4 → ℂ) × (ℂ × ℂ) ↦ (q.1 3 - q.1 0).re).tendsto
        _).eventually_const_lt (half_lt_self (by simpa using sub_pos.mpr hac))
    filter_upwards [h1, h2, closedBall_mem_nhds q₀ (half_pos hε)] with q hq1 hq2 hq3
    exact ⟨hq1.le, hq2.le, hq3⟩
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (betaIntegral_convergent (by simpa using hβ) (by simpa using hγ))).norm.mul_const C
  · rintro u hu q ⟨hqa, hqc, hq⟩
    have hu' : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hone : 1 - (u : ℂ) = ((1 - u : ℝ) : ℂ) := by push_cast; ring
    dsimp only
    rw [norm_mul, norm_mul, hone, norm_mul (_ ^ ((β : ℂ) - 1))]
    gcongr
    · exact hpow hu hqa
    · exact hpow hu' hqc
    · exact hC (u, q) ⟨Ioo_subset_Icc_self hu, hq⟩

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
  simp_rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine TauCeti.analyticOnNhd_integral_of_dominated ?_ ?_ ?_ ?_
  · have ha : Continuous fun q : (Fin 4 → ℂ) × (ℂ × ℂ) ↦ (q.1 0).re := by fun_prop
    have hc : Continuous fun q : (Fin 4 → ℂ) × (ℂ × ℂ) ↦ (q.1 3).re := by fun_prop
    exact (isOpen_lt continuous_const ha).inter ((isOpen_lt ha hc).inter
      (isOpen_appellDomain1.preimage continuous_snd))
  · rintro q ⟨ha, hac, hxy⟩
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegrable_appellF1EulerIntegrand _ _ ha hac hxy)).aestronglyMeasurable
  · rintro q ⟨ha, hac, hxy⟩
    obtain ⟨N, hN, bound, hbi, hbound⟩ := exists_bound_appellF1EulerIntegrand ha hac hxy
    exact ⟨N, hN, bound, hbi, (ae_restrict_mem measurableSet_Ioo).mono hbound⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rintro q ⟨-, -, hxy⟩
    obtain ⟨hx, hy⟩ := mem_appellDomain1.1 hxy
    have h0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.1.ne'
    have h1 : 1 - (u : ℂ) ≠ 0 := by
      rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]
      linarith [hu.2]
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.mul ?_ (.mul ?_ ?_))
    · exact (DifferentiableAt.const_cpow (by fun_prop) (Or.inl h0)).mul
        (DifferentiableAt.const_cpow (by fun_prop) (Or.inl h1))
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
  have hbin (r z : ℂ) (hz : ‖z‖ < 1) :
      HasSum (fun n : ℕ => Ring.multichoose r n * z ^ n) ((1 - z) ^ (-r)) := by
    have h := TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := r) hz
    rwa [one_div, ← cpow_neg] at h
  refine ((hbin b _ hxu).mul (hbin b' _ hyu) (summable_mul_of_summable_norm
    (TauCeti.summable_norm_multichoose_mul_pow_of_norm_lt_one b hxu)
    (TauCeti.summable_norm_multichoose_mul_pow_of_norm_lt_one b' hyu))).congr_fun fun p => ?_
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
  set w : ℝ → ℂ := fun u => (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (c - a - 1)
  have hw : IntervalIntegrable w volume 0 1 :=
    betaIntegral_convergent ha (by simpa using sub_pos.mpr hac)
  -- The coefficient of `u ^ (m + n)` in the product of the two binomial series.
  set d : ℕ × ℕ → ℂ := fun p =>
    Ring.multichoose b p.1 * x ^ p.1 * (Ring.multichoose b' p.2 * y ^ p.2)
  have hd : Summable fun p => ‖d p‖ :=
    (TauCeti.summable_norm_multichoose_mul_pow_of_norm_lt_one b hx).mul_norm
      (TauCeti.summable_norm_multichoose_mul_pow_of_norm_lt_one b' hy)
  -- Integrate term by term against the Beta weight, by dominated convergence over `ℕ × ℕ`.
  -- The power is written `(1 * u) ^ (m + n)`, the form `(z * t) ^ n` with `z = 1` of the moment
  -- lemma `inv_Gamma_mul_integral_mul_pow`.
  have hdct := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun p u => w u * (d p * ((1 : ℂ) * u) ^ (p.1 + p.2)))
    (f := fun u => w u * ((1 - x * u) ^ (-b) * (1 - y * u) ^ (-b')))
    (μ := volume) (a := 0) (b := 1) (fun p u => ‖w u‖ * ‖d p‖)
    (fun p => by
      rw [uIoc_of_le zero_le_one]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (hw.mul_continuousOn (by fun_prop))).aestronglyMeasurable)
    (fun p => ae_of_all _ fun u hu => by
      rw [uIoc_of_le zero_le_one] at hu
      rw [norm_mul (w u), norm_mul (d p), norm_pow, one_mul, norm_real,
        Real.norm_of_nonneg hu.1.le]
      gcongr
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hu.1.le hu.2))
    (ae_of_all _ fun u _ => hd.mul_left ‖w u‖)
    (by
      simp_rw [tsum_mul_left]
      exact hw.norm.mul_const _)
    (ae_of_all _ fun u hu => by
      rw [uIoc_of_le zero_le_one] at hu
      exact (hasSum_appellF1EulerKernel b b' hx hy hu).mul_left (w u))
  -- Each term is a moment of the Beta weight.
  rw [appellF1EulerIntegral_def]
  refine (hdct.mul_left (Gamma a * Gamma (c - a))⁻¹).congr_fun fun p => ?_
  simp only [w]
  rw [inv_Gamma_mul_integral_mul_pow ha hac (d p) 1 (p.1 + p.2), appellF1Coeff_def]
  simp only [d, TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer, one_pow,
    mul_one]
  ring

end Complex
