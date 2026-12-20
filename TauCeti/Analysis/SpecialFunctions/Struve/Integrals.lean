/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Struve.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Fourier.RiemannLebesgue
import TauCeti.Analysis.Fourier.SineTransform
import TauCeti.Analysis.SpecialFunctions.Beta.OneSubSq
import TauCeti.Analysis.SpecialFunctions.Beta.Trigonometric
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Struve.Poisson
import TauCeti.Analysis.SpecialFunctions.Struve.Primitives
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerSeries

/-!
# Definite integrals of the Struve function `𝐇_ν`

* Sonine's integral (DLMF 11.7.7): for `−3/2 < Re ν < 1/2` and `z ≠ 0`,
  `∫₀^{π/2} 𝐇_ν(z sin θ) (sin θ)^{ν+1} (cos θ)^{−2ν} dθ`
  `  = 2^{−ν} π^{−1/2} Γ(1/2 − ν) z^{ν−1} (1 − cos z)`.
* The improper integral `∫₀^∞ t^{−ν−1} 𝐇_ν(t) dt = π / (2^{ν+1} Γ(ν + 1))` for `Re ν > −3/2`
  (DLMF 11.7.10), and its cases `∫₀^∞ 𝐇₀(t) t⁻¹ dt = π/2` and `∫₀^∞ 𝐇₁(t) t⁻² dt = π/4`
  (DLMF 11.7.8). These are limits of integrals over `[0, R]` as `R → ∞`.

Sonine's integral is computed by integrating the power series of `𝐇_ν` term by term: the terms are
trigonometric Beta integrals, and their sum is the cosine series without its first term. The
improper integral is, for `Re ν > −1/2`, the Dirichlet integral of a sine transform, since
Poisson's integral writes `t^{−ν} 𝐇_ν(t)` as the sine transform of a multiple of
`(1 − u²)^{ν−1/2}` on `(0, 1]`. The range `−3/2 < Re ν ≤ −1/2` follows from an integration by
parts, which raises the order by one.

## Main results

* `Complex.integral_struveH_mul_sin_mul_cpow_mul_cpow`: Sonine's integral.
* `Complex.tendsto_integral_cpow_mul_struveH_atTop`: the integral of `t^{−ν−1} 𝐇_ν(t)`.
* `Complex.tendsto_integral_struveH_zero_div_atTop`,
  `Complex.tendsto_integral_struveH_one_div_sq_atTop`: the integrals of `𝐇₀(t) / t` and
  `𝐇₁(t) / t²`.

Sonine's integral and the integrals at the orders `0` and `1` are adapted from
`DLMF/Struve/Representations/BarnesAndSonine.lean` (`struveH_sonine`,
`struveH_integral_zero_div`, `struveH_integral_one_div_sq`) of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>). The integral at a general order is
`struveH_integral_mellin_zero` in `DLMF/Struve/Representations/Mellin.lean` there, with the same
two steps; here the boundary term is treated by the Riemann–Lebesgue lemma instead of asymptotic
expansions.

## References

* *NIST Digital Library of Mathematical Functions*, §11.7(ii)–(iii), <https://dlmf.nist.gov/11.7>.
* I. S. Gradshteyn and I. M. Ryzhik, *Table of Integrals, Series, and Products*, 6.811.1 and
  6.813.1–6.813.2.
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions of
  Mathematical Physics*, Springer, 1966, §3.10.3.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Nat Real Topology

namespace Complex

/-! ### Sonine's integral -/

/-- The cosine series without its first term, divided by `-(z/2)²`. -/
private theorem hasSum_one_sub_cos {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => (-(z / 2) ^ 2) ^ k / (Gamma (k + 3 / 2) * (k + 1)!))
      (4 * (1 - cos z) / (√π * z ^ 2)) := by
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h := ((hasSum_nat_add_iff' 1).2 (hasSum_cos z)).mul_left (-4 / (√π * z ^ 2))
  rw [Finset.sum_range_one, mul_zero, pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
    one_mul, div_one, show -4 / (√π * z ^ 2) * (cos z - 1) = 4 * (1 - cos z) / (√π * z ^ 2) by
      ring] at h
  refine h.congr_fun fun k => ?_
  have : ((2 * (k + 1))! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have : ((k + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hΓ : Gamma (k + 3 / 2) = (2 * (k + 1))! * √π / (4 ^ (k + 1) * (k + 1)!) := by
    rw [← Gamma_natCast_add_half_eq_factorial]
    push_cast
    ring_nf
  have h4 : (4 : ℂ) ^ (k + 1) = 2 ^ (2 * k) * 4 := by rw [pow_succ, pow_mul]; norm_num
  rw [hΓ, h4, neg_pow, div_pow, div_pow, ← pow_mul,
    ← pow_mul, mul_add, pow_add z, pow_succ (-1 : ℂ)]
  field_simp

/-- The moments of the weight in Sonine's integral:
`∫₀^{π/2} (sin θ)^{2k} (sin θ)^{2ν+2} (cos θ)^{−2ν} dθ`
`  = Γ(ν + 3/2 + k) Γ(1/2 − ν) / (2 (k + 1)!)`. -/
private theorem integral_sin_pow_mul_sin_cpow_mul_cos_cpow {ν : ℂ} (hν : -3 / 2 < ν.re)
    (hν' : ν.re < 1 / 2) (k : ℕ) :
    ∫ θ in (0 : ℝ)..π / 2, (Real.sin θ : ℂ) ^ (2 * k) *
        ((Real.sin θ : ℂ) ^ (2 * (ν + 3 / 2) - 1) * (Real.cos θ : ℂ) ^ (2 * (1 / 2 - ν) - 1)) =
      Gamma (ν + 3 / 2 + k) * Gamma (1 / 2 - ν) / (2 * (k + 1)!) := by
  have ha : 0 < (ν + 3 / 2 + k).re := by
    simp only [add_re, div_ofNat_re, re_ofNat, natCast_re]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hb : 0 < (1 / 2 - ν).re := by simpa using hν'
  have hΓ : ν + 3 / 2 + k + (1 / 2 - ν) = ((k + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
  have h := integral_sin_cpow_mul_cos_cpow ha hb
  rw [hΓ, Gamma_nat_eq_factorial] at h
  have hhalf : Gamma (ν + 3 / 2 + k) * Gamma (1 / 2 - ν) / (2 * (k + 1)!) =
      1 / 2 * (Gamma (ν + 3 / 2 + k) * Gamma (1 / 2 - ν) / (k + 1)!) := by ring
  rw [hhalf, ← h]
  refine intervalIntegral.integral_congr_Ioo_of_le (by positivity) fun θ hθ => ?_
  have hs : (Real.sin θ : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])).ne'
  rw [← mul_assoc, ← cpow_natCast, ← cpow_add _ _ hs]
  congr 2
  push_cast
  ring

/-- On `(0, π/2)` the integrand of Sonine's integral is `(z/2)^{ν+1}` times the weight
`(sin θ)^{2ν+2} (cos θ)^{−2ν}` times an entire function of `z sin θ`. -/
private theorem struveH_mul_sin_mul_cpow_mul_cpow_eq (ν z : ℂ) {θ : ℝ} (hθ : 0 < Real.sin θ) :
    struveH ν (z * Real.sin θ) * (Real.sin θ : ℂ) ^ (ν + 1) * (Real.cos θ : ℂ) ^ (-2 * ν) =
      (z / 2) ^ (ν + 1) *
        ((Real.sin θ : ℂ) ^ (2 * (ν + 3 / 2) - 1) * (Real.cos θ : ℂ) ^ (2 * (1 / 2 - ν) - 1) *
          regularizedHGFun {1} {3 / 2, ν + 3 / 2} (-(z * Real.sin θ / 2) ^ 2)) := by
  have hs : (Real.sin θ : ℂ) ≠ 0 := ofReal_ne_zero.2 hθ.ne'
  have h1 : z * Real.sin θ / 2 = Real.sin θ * (z / 2) := by ring
  have h2 : (Real.sin θ : ℂ) ^ (2 * (ν + 3 / 2) - 1) =
      (Real.sin θ : ℂ) ^ (ν + 1) * (Real.sin θ : ℂ) ^ (ν + 1) := by
    rw [← cpow_add _ _ hs]
    ring_nf
  have h3 : 2 * (1 / 2 - ν) - 1 = -2 * ν := by ring
  rw [struveH_def, h1, ofReal_mul_cpow hθ.le, h2, h3]
  ring

/-- **Sonine's integral for the Struve function** (DLMF 11.7.7): for `−3/2 < Re ν < 1/2` and every
`z ≠ 0`, with principal powers,
`∫₀^{π/2} 𝐇_ν(z sin θ) (sin θ)^{ν+1} (cos θ)^{−2ν} dθ`
`  = 2^{−ν} π^{−1/2} Γ(1/2 − ν) z^{ν−1} (1 − cos z)`. -/
theorem integral_struveH_mul_sin_mul_cpow_mul_cpow {ν z : ℂ} (hν : -3 / 2 < ν.re)
    (hν' : ν.re < 1 / 2) (hz : z ≠ 0) :
    ∫ θ in (0 : ℝ)..π / 2, struveH ν (z * Real.sin θ) * (Real.sin θ : ℂ) ^ (ν + 1) *
        (Real.cos θ : ℂ) ^ (-2 * ν) =
      2 ^ (-ν) * (√π : ℂ)⁻¹ * Gamma (1 / 2 - ν) * z ^ (ν - 1) * (1 - cos z) := by
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have ha : 0 < (ν + 3 / 2).re := by
    simp only [add_re, div_ofNat_re, re_ofNat]
    linarith
  have hb : 0 < (1 / 2 - ν).re := by simpa using hν'
  have hhalf : (z / 2) ^ (ν + 1) = z ^ (ν + 1) / 2 ^ (ν + 1) := by
    simpa using TauCeti.div_ofReal_cpow zero_le_two z (ν + 1)
  -- Integrate the power series of the entire factor term by term.
  have hser := (intervalIntegrable_sin_cpow_mul_cos_cpow ha hb).hasSum_integral_pow_mul
    Real.continuous_sin.continuousOn (fun k => 2 * k)
    (c := fun k => (Gamma (3 / 2 + k))⁻¹ * (Gamma (ν + 3 / 2 + k))⁻¹ * (-(z / 2) ^ 2) ^ k)
    (f := fun θ => regularizedHGFun {1} {3 / 2, ν + 3 / 2} (-(z * Real.sin θ / 2) ^ 2))
    fun θ _ => by
      have h := hasSum_regularizedHGFun (a := {1}) (b := {3 / 2, ν + 3 / 2}) (by simp)
        (-(z * Real.sin θ / 2) ^ 2)
      refine h.congr_fun fun k => ?_
      rw [show -(z * Real.sin θ / 2) ^ 2 = -(z / 2) ^ 2 * (Real.sin θ : ℂ) ^ 2 by ring, mul_pow,
        ← pow_mul]
      simp [mul_assoc]
  have hsum := hser.unique (((hasSum_one_sub_cos hz).mul_left (Gamma (1 / 2 - ν) / 2)).congr_fun
    fun k => ?_)
  · rw [intervalIntegral.integral_congr_Ioo_of_le (by positivity) fun θ hθ =>
      struveH_mul_sin_mul_cpow_mul_cpow_eq ν z
        (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])),
      intervalIntegral.integral_const_mul, hsum, hhalf, cpow_add _ _ hz,
      cpow_sub _ _ hz, cpow_add _ _ two_ne_zero, cpow_neg, cpow_one, cpow_one]
    have h2 : (2 : ℂ) ^ ν ≠ 0 := by simp [cpow_eq_zero_iff]
    field_simp
    ring
  · have hΓ : Gamma (ν + 3 / 2 + k) ≠ 0 := Gamma_ne_zero_of_re_pos (by
      simp only [add_re, natCast_re] at ha ⊢
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    rw [integral_sin_pow_mul_sin_cpow_mul_cos_cpow hν hν', add_comm (k : ℂ)]
    generalize Gamma (ν + 3 / 2 + k) = G at hΓ ⊢
    field_simp

/-! ### The integral of `t^{−ν−1} 𝐇_ν(t)` -/

/-- The branch powers in `t^{−ν−1} 𝐇_ν(t)` cancel for `t ≠ 0`, giving an entire function. -/
private theorem cpow_neg_sub_one_mul_struveH (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    z ^ (-ν - 1) * struveH ν z =
      regularizedHGFun {1} {3 / 2, ν + 3 / 2} (-(z / 2) ^ 2) / 2 ^ (ν + 1) := by
  rw [cpow_sub _ _ hz, cpow_one, div_mul_eq_mul_div, cpow_neg_mul_struveH]
  field_simp

/-- For every `ν` the function `t^{−ν−1} 𝐇_ν(t)` is integrable on every bounded interval of the
real line: away from `t = 0` it agrees with an entire function. -/
theorem intervalIntegrable_cpow_neg_sub_one_mul_struveH (ν : ℂ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (-ν - 1) * struveH ν t) volume a b := by
  have hc : Continuous fun t : ℝ =>
      regularizedHGFun {1} {3 / 2, ν + 3 / 2} (-((t : ℂ) / 2) ^ 2) / 2 ^ (ν + 1) :=
    ((differentiable_regularizedHGFun_of_card_le (by simp)).continuous.comp
      (by fun_prop)).div_const _
  refine (hc.intervalIntegrable a b).congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht
  exact (cpow_neg_sub_one_mul_struveH ν (ofReal_ne_zero.2 (by simpa using ht))).symm

/-- The density `(1 − u²)^{ν−1/2}` on `(0, 1]` whose sine transform is a multiple of
`t^{−ν} 𝐇_ν(t)`. -/
private def poissonDensity (ν : ℂ) : ℝ → ℂ :=
  (Ioc (0 : ℝ) 1).indicator fun u => (1 - (u : ℂ) ^ 2) ^ (ν - 1 / 2)

private theorem integrable_poissonDensity {ν : ℂ} (hν : -1 / 2 < ν.re) :
    Integrable (poissonDensity ν) := by
  have hs : -1 < (ν - 1 / 2).re := by
    simp only [sub_re, div_ofNat_re, one_re]
    linarith
  exact (integrable_indicator_iff measurableSet_Ioc).2
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegrable_one_sub_sq_cpow hs))

private theorem integrable_smul_poissonDensity {ν : ℂ} (hν : -1 / 2 < ν.re) :
    Integrable fun u => u • poissonDensity ν u := by
  have hb : ∀ u, ‖(Ioc (0 : ℝ) 1).indicator id u‖ ≤ 1 := fun u => by
    by_cases hu : u ∈ Ioc (0 : ℝ) 1
    · simpa [hu, abs_of_pos hu.1] using hu.2
    · simp [hu]
  refine ((integrable_poissonDensity hν).bdd_smul 1
    (measurable_id.indicator measurableSet_Ioc).aestronglyMeasurable
    (Eventually.of_forall hb)).congr (Eventually.of_forall fun u => ?_)
  by_cases hu : u ∈ Ioc (0 : ℝ) 1 <;> simp [poissonDensity, hu]

/-- Integrals against the density on the whole line are integrals over `[0, 1]`. -/
private theorem integral_smul_poissonDensity (ν : ℂ) (f : ℝ → ℝ) :
    ∫ u, f u • poissonDensity ν u =
      ∫ u in (0 : ℝ)..1, (1 - (u : ℂ) ^ 2) ^ (ν - 1 / 2) * f u := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  by_cases hu : u ∈ Ioc (0 : ℝ) 1 <;> simp [poissonDensity, hu, mul_comm]

/-- Poisson's integral as a sine transform: for `Re ν > −1/2` and real `t`, the function
`t^{−ν} 𝐇_ν(t)` is a multiple of the sine transform of `(1 − u²)^{ν−1/2}` on `(0, 1]`. -/
private theorem cpow_neg_mul_struveH_eq_integral {ν : ℂ} (hν : -1 / 2 < ν.re) (t : ℝ) :
    (t : ℂ) ^ (-ν) * struveH ν t = 2 * (2 : ℂ) ^ (-ν) * ((√π : ℂ) * Gamma (ν + 1 / 2))⁻¹ *
      ∫ u, Real.sin (t * u) • poissonDensity ν u := by
  have h2 : ((t : ℂ) / 2) ^ ν = (t : ℂ) ^ ν / 2 ^ ν := by
    simpa using TauCeti.div_ofReal_cpow zero_le_two (t : ℂ) ν
  rcases eq_or_ne t 0 with rfl | ht
  · simp [cpow_neg_mul_struveH]
  have h1 : (t : ℂ) ^ (-ν) * (t : ℂ) ^ ν = 1 := by
    rw [← cpow_add _ _ (ofReal_ne_zero.2 ht), neg_add_cancel, cpow_zero]
  rw [struveH_eq_integral hν, integral_smul_poissonDensity ν fun u => Real.sin (t * u),
    h2, cpow_neg (2 : ℂ) ν]
  simp only [ofReal_sin, ofReal_mul]
  linear_combination
    2 * ((2 : ℂ) ^ ν)⁻¹ * ((√π : ℂ) * Gamma (ν + 1 / 2))⁻¹ * h1 *
      ∫ u in (0 : ℝ)..1, (1 - (u : ℂ) ^ 2) ^ (ν - 1 / 2) * sin (t * u)

/-- **Riemann–Lebesgue for Poisson's integral**: `t^{−ν} 𝐇_ν(t) → 0` as `t → ∞`, for
`Re ν > −1/2`. -/
theorem tendsto_cpow_neg_mul_struveH_atTop {ν : ℂ} (hν : -1 / 2 < ν.re) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ (-ν) * struveH ν t) atTop (𝓝 0) := by
  have h := ((integrable_poissonDensity hν).tendsto_integral_sin_smul_atTop.comp
    (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < 2 * π))).const_mul
      (2 * (2 : ℂ) ^ (-ν) * ((√π : ℂ) * Gamma (ν + 1 / 2))⁻¹)
  rw [mul_zero] at h
  refine h.congr fun t => ?_
  have harg (u : ℝ) : 2 * π * (id t / (2 * π)) * u = t * u := by
    rw [id, mul_div_cancel₀ _ (by positivity)]
  rw [cpow_neg_mul_struveH_eq_integral hν t]
  simp only [Function.comp_apply, harg, coe_smul]

/-- The limit of the Dirichlet integral of the sine transform in Poisson's integral. -/
private theorem mul_smul_integral_sign_smul_poissonDensity {ν : ℂ} (hν : -1 / 2 < ν.re) :
    2 * (2 : ℂ) ^ (-ν) * ((√π : ℂ) * Gamma (ν + 1 / 2))⁻¹ *
        ((π / 2 : ℝ) • ∫ u, Real.sign u • poissonDensity ν u) =
      π / (2 ^ (ν + 1) * Gamma (ν + 1)) := by
  have hs : -1 < (ν - 1 / 2).re := by
    simp only [sub_re, div_ofNat_re, one_re]
    linarith
  have hsign : ∫ u, Real.sign u • poissonDensity ν u = ∫ u, (1 : ℝ) • poissonDensity ν u := by
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Ioc (0 : ℝ) 1
    · simp [Real.sign_of_pos hu.1]
    · simp [poissonDensity, hu]
  have hm := integral_one_sub_sq_cpow_mul_pow hs 0
  simp only [pow_zero, Nat.cast_zero, zero_add, Gamma_one_half_eq_sqrt,
    show ν - 1 / 2 + 1 = ν + 1 / 2 by ring, show 1 / 2 + (ν + 1 / 2) = ν + 1 by ring] at hm
  have hΓ : Gamma (ν + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp only [add_re, div_ofNat_re, one_re]
    linarith)
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [hsign, integral_smul_poissonDensity ν fun _ => 1]
  simp only [ofReal_one]
  rw [hm, cpow_neg, cpow_add _ _ two_ne_zero, cpow_one, real_smul]
  generalize Gamma (ν + 1 / 2) = G at hΓ ⊢
  push_cast
  field_simp

/-- The case `Re ν > −1/2`, where `t^{−ν} 𝐇_ν(t)` is a sine transform. -/
private theorem tendsto_integral_cpow_mul_struveH_atTop_aux {ν : ℂ} (hν : -1 / 2 < ν.re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (t : ℂ) ^ (-ν - 1) * struveH ν t) atTop
      (𝓝 (π / (2 ^ (ν + 1) * Gamma (ν + 1)))) := by
  have h := ((integrable_poissonDensity hν).tendsto_integral_inv_smul_integral_sin_smul_atTop
    (integrable_smul_poissonDensity hν)).const_mul
      (2 * (2 : ℂ) ^ (-ν) * ((√π : ℂ) * Gamma (ν + 1 / 2))⁻¹)
  rw [mul_smul_integral_sign_smul_poissonDensity hν] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_Ioo_of_le hR fun t ht => ?_
  rw [cpow_sub _ _ (ofReal_ne_zero.2 ht.1.ne'), cpow_one, div_mul_eq_mul_div,
    cpow_neg_mul_struveH_eq_integral hν t, real_smul, ofReal_inv]
  ring

/-- `integral_cpow_mul_struveH_eq_add` for `R ≥ 0`. -/
private theorem integral_cpow_mul_struveH_eq_add_of_nonneg (ν : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, (t : ℂ) ^ (-ν - 1) * struveH ν t =
      (R : ℂ) ^ (-(ν + 1)) * struveH (ν + 1) R +
        2 * (ν + 1) * ∫ t in (0 : ℝ)..R, (t : ℂ) ^ (-(ν + 1) - 1) * struveH (ν + 1) t := by
  have hd (z : ℂ) : HasDerivAt (fun w => w ^ (-(ν + 1)) * struveH (ν + 1) w) _ z :=
    hasDerivAt_cpow_neg_mul_struveH (ν + 1) z
  have h1 := intervalIntegrable_cpow_neg_sub_one_mul_struveH ν 0 R
  have h2 := (intervalIntegrable_cpow_neg_sub_one_mul_struveH (ν + 1) 0 R).const_mul (2 * (ν + 1))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    (f := fun t : ℝ => (t : ℂ) ^ (-(ν + 1)) * struveH (ν + 1) t)
    (fun t _ => (hd t).comp_ofReal.continuousAt.continuousWithinAt) (fun t ht => ?_) (h1.sub h2)
  · rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul] at h
    have h0 : ((0 : ℝ) : ℂ) ^ (-(ν + 1)) * struveH (ν + 1) ((0 : ℝ) : ℂ) = 0 := by
      rw [cpow_neg_mul_struveH, ofReal_zero, zero_div, zero_mul]
    rw [h0, sub_zero] at h
    rw [← h, sub_add_cancel]
  · have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.1.ne'
    have hs : (t : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 ht.1
    refine (((hasDerivAt_id' (t : ℂ)).cpow_const (c := -(ν + 1)) hs).mul
      (hasDerivAt_struveH' (ν + 1) hs)).comp_ofReal.congr_deriv ?_
    rw [add_sub_cancel_right, show -(ν + 1) = -ν - 1 by ring, cpow_sub (-ν - 1) _ ht0, cpow_one]
    field_simp
    ring

/-- `t^{−ν−1} 𝐇_ν(t)` is even, so its integral from `0` is odd. -/
private theorem integral_cpow_neg_sub_one_mul_struveH_neg (ν : ℂ) (R : ℝ) :
    ∫ t in (0 : ℝ)..-R, (t : ℂ) ^ (-ν - 1) * struveH ν t =
      -∫ t in (0 : ℝ)..R, (t : ℂ) ^ (-ν - 1) * struveH ν t := by
  have heven (t : ℝ) : ((-t : ℝ) : ℂ) ^ (-ν - 1) * struveH ν (-t : ℝ) =
      (t : ℂ) ^ (-ν - 1) * struveH ν t := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht
    rw [ofReal_neg, cpow_neg_sub_one_mul_struveH ν (neg_ne_zero.2 ht'),
      cpow_neg_sub_one_mul_struveH ν ht', neg_div, neg_sq]
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := -R)
    fun t : ℝ => (t : ℂ) ^ (-ν - 1) * struveH ν t
  simp only [heven, neg_neg, neg_zero] at h
  rw [h, intervalIntegral.integral_symm]

/-- Integration by parts: raising the order by one in the integral of `t^{−ν−1} 𝐇_ν(t)`. -/
private theorem integral_cpow_mul_struveH_eq_add (ν : ℂ) (R : ℝ) :
    ∫ t in (0 : ℝ)..R, (t : ℂ) ^ (-ν - 1) * struveH ν t =
      (R : ℂ) ^ (-(ν + 1)) * struveH (ν + 1) R +
        2 * (ν + 1) * ∫ t in (0 : ℝ)..R, (t : ℂ) ^ (-(ν + 1) - 1) * struveH (ν + 1) t := by
  rcases le_total 0 R with hR | hR
  · exact integral_cpow_mul_struveH_eq_add_of_nonneg ν hR
  -- both sides are odd in `R`
  have h := integral_cpow_mul_struveH_eq_add_of_nonneg ν (neg_nonneg.2 hR)
  have hodd : ((-R : ℝ) : ℂ) ^ (-(ν + 1)) * struveH (ν + 1) (-R : ℝ) =
      -((R : ℂ) ^ (-(ν + 1)) * struveH (ν + 1) R) := by
    simp only [ofReal_neg, cpow_neg_mul_struveH, neg_div, neg_sq]
    ring
  rw [integral_cpow_neg_sub_one_mul_struveH_neg, integral_cpow_neg_sub_one_mul_struveH_neg (ν + 1),
    hodd] at h
  linear_combination -h

/-- For `Re ν > −3/2`, as an improper integral,
`∫₀^∞ t^{−ν−1} 𝐇_ν(t) dt = π / (2^{ν+1} Γ(ν + 1))` (DLMF 11.7.10). At `ν = −1`, a pole of
`Γ(ν + 1)`, the integral is `0`, and so is the right side with Mathlib's `Γ(0) = 0`. -/
theorem tendsto_integral_cpow_mul_struveH_atTop {ν : ℂ} (hν : -3 / 2 < ν.re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (t : ℂ) ^ (-ν - 1) * struveH ν t) atTop
      (𝓝 (π / (2 ^ (ν + 1) * Gamma (ν + 1)))) := by
  have hν1 : -1 / 2 < (ν + 1).re := by
    rw [add_re, one_re]
    linarith
  have h := (tendsto_cpow_neg_mul_struveH_atTop hν1).add
    ((tendsto_integral_cpow_mul_struveH_atTop_aux hν1).const_mul (2 * (ν + 1)))
  have hlim : 0 + 2 * (ν + 1) * (π / (2 ^ (ν + 1 + 1) * Gamma (ν + 1 + 1))) =
      π / (2 ^ (ν + 1) * Gamma (ν + 1)) := by
    rcases eq_or_ne (ν + 1) 0 with h0 | h0
    · simp [h0]
    · rw [Gamma_add_one _ h0, cpow_add (ν + 1) _ two_ne_zero, cpow_one]
      field_simp
      ring
  rw [hlim] at h
  exact h.congr fun R => (integral_cpow_mul_struveH_eq_add ν R).symm

/-- As an improper integral, `∫₀^∞ 𝐇₀(t) t⁻¹ dt = π/2` (DLMF 11.7.8). -/
theorem tendsto_integral_struveH_zero_div_atTop :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, struveH 0 t / t) atTop (𝓝 (π / 2)) := by
  have h := tendsto_integral_cpow_mul_struveH_atTop (ν := 0) (by norm_num)
  simpa [cpow_neg_one, div_eq_inv_mul] using h

/-- As an improper integral, `∫₀^∞ 𝐇₁(t) t⁻² dt = π/4` (DLMF 11.7.8). -/
theorem tendsto_integral_struveH_one_div_sq_atTop :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, struveH 1 t / (t : ℂ) ^ 2) atTop (𝓝 (π / 4)) := by
  have h := tendsto_integral_cpow_mul_struveH_atTop (ν := 1) (by norm_num)
  have h2 : (-1 - 1 : ℂ) = -(2 : ℕ) := by norm_num
  have h3 : (2 : ℂ) ^ (1 + 1 : ℂ) * Gamma (1 + 1) = 4 := by
    rw [show (1 + 1 : ℂ) = (2 : ℕ) by norm_num, cpow_natCast, Nat.cast_ofNat,
      Gamma_ofNat_eq_factorial]
    norm_num
  simp only [h2, h3, cpow_neg, cpow_natCast] at h
  simpa only [div_eq_inv_mul] using h

end Complex
