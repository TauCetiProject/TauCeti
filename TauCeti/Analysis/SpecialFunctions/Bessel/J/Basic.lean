/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.LargeParameter
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Power series, circle integrals and plane integrals for `Complex.besselJ`

Mathlib defines the Bessel function of the first kind `Complex.besselJ ν z` through the regularized
hypergeometric function `₀F₁`, establishes its parity and `J_{-n}(z) = (-1)^n J_n(z)` for integer
orders, and proves analyticity on `Complex.slitPlane` (and on all of `ℂ` for integer orders).

This file develops the power series, the dependence of `J_ν(at)` on a real variable `t`, full-period
circle integrals and polar plane integrals of `Complex.besselJ`, paralleling the real
modified-Bessel development in
`TauCeti/Analysis/SpecialFunctions/Bessel/I.lean`:

* Power series: `Complex.hasSum_besselJ` expresses `J_ν(z)` as its alternating power series
  `∑ⱼ (-1)^j (z / 2)^(2 j + ν) / (j! Γ(j + ν + 1))` at every `(ν, z)` without restriction,
  specializing to natural orders (`Complex.hasSum_besselJ_natCast`) and to order zero
  (`Complex.hasSum_besselJ_zero_left`). Splitting off the power `zᵛ` leaves the entire function
  `E_ν(y) = 2⁻ᵛ ₀𝐅₁(; ν + 1; -y/4)` (`Complex.besselJEntire`, with its power series
  `Complex.hasSum_besselJEntire` and `Complex.differentiable_besselJEntire`), with derivative
  `E_ν' = -E_{ν+1}/2` (`Complex.hasDerivAt_besselJEntire`) and the recurrence
  `E_ν(y) = 2 (ν + 1) E_{ν+1}(y) - y E_{ν+2}(y)` (`Complex.besselJEntire_eq_mul_sub_mul`), and
  `J_ν(z) = zᵛ E_ν(z²)` (`Complex.besselJ_eq_cpow_mul_besselJEntire`). In particular `J_ν` is
  measurable (`Complex.measurable_besselJ`). With principal branches,
  `J_ν(2 √x) = x^{ν/2} ₀𝐅₁(; ν + 1; -x)` for every complex `x`
  (`Complex.besselJ_two_mul_cpow_one_div_two`).
* The function `t ↦ J_ν(at)` of a real variable: for every complex `a` it is `a^ν t^ν E_ν(a² t²)`
  for `t ≥ 0` (`Complex.besselJ_mul_ofReal`) and has derivative `(ν/t) J_ν(at) − a J_{ν+1}(at)`
  (`Complex.hasDerivAt_besselJ_const_mul_ofReal`), equivalently `a J_{ν−1}(at) − (ν/t) J_ν(at)`
  (`Complex.hasDerivAt_besselJ_const_mul_ofReal'`), at every real `t ≠ 0`, whether or not `at` lies
  on the cut of `J_ν`. The two forms are related by the scaled recurrence
  `(2ν/z) J_ν(az) = a (J_{ν−1}(az) + J_{ν+1}(az))` (`Complex.two_mul_div_mul_besselJ_const_mul`,
  `HasDerivAt.besselJ_const_mul_sub_one_of_add_one`).
* `Complex.sqrt_mul_besselJ_two_div_mul_rpow` gives the series form of
  `√x J_ν((2/m) x^{m/2})` for real `x > 0`, `m` and complex `ν`.
  For positive `m` and real `ν`, `Complex.rpow_mul_mul_sqrt_mul_besselJ_two_div_mul_rpow`
  cancels the inverse power of `m` against Smirnov's prefactor.
* Circle integrals: the full-period Hansen–Bessel representation
  `∫_{-π}^{π} e^{i z cos θ} e^{i n θ} dθ = 2 π i^n J_n(z)` for every `z ∈ ℂ` and `n ∈ ℤ`
  (`Complex.integral_exp_I_mul_cos_mul_exp`) and its `[0, 2π]` form
  (`Complex.integral_zero_two_pi_exp_I_mul_cos_mul_exp`), proved via the shared Fourier-series
  evaluation `Complex.hasSum_pow_div_factorial_integral_exp_mul_cos_mul_cexp`, and the phase form
  `∫₀^{2π} e^{i(nθ − z sin θ)} dθ = 2π J_n(z)` (`Complex.integral_exp_mul_sub_mul_sin_mul_I`).
  At order zero these give Bessel's integral for `J₀`: `∫_{-π}^{π} e^{i a cos θ} dθ = 2 π J_0(a)`
  (`Complex.integral_exp_mul_cos_mul_I`) and `J_0(a) = (2π)⁻¹ ∫_0^{2π} e^{i a cos θ} dθ`
  (`Complex.besselJ_zero_left_eq_integral`), DLMF 10.9.1 at `n = 0`. The right side is the
  average of the plane wave `e^{i a cos φ}` over all directions.
* Plane integrals: in polar coordinates, the plane integral of `e^{i k(|z|) Re z} h(|z|)` reduces
  to the one-dimensional integral `2π ∫₀^∞ J₀(r k(r)) h(r) r dr`
  (`Complex.integral_exp_re_mul_mul_I_mul_eq_integral_besselJ`). With a constant `k` this is the
  two-dimensional Fourier transform of a radial function as a Hankel transform of order zero; with
  `k(r) = r²/12 + x` it is how the representation DLMF 9.11.3 of the square of the Airy function
  is derived.

## Main results

* `Complex.hasSum_besselJ`, `Complex.hasSum_besselJ_natCast`, `Complex.hasSum_besselJ_zero_left`
* `Complex.norm_besselJ_le`, `Complex.norm_besselJ_natCast_le`: the bound
  `|(z/2)^ν| / |Γ(ν + 1)| exp(|z|²/4)` for `Re ν ≥ 0`, and its factorial form for natural orders.
* `Complex.besselJEntire`, `Complex.hasSum_besselJEntire`, `Complex.besselJEntire_zero_right`,
  `Complex.differentiable_besselJEntire`,
  `Complex.hasDerivAt_besselJEntire`, `Complex.besselJEntire_eq_mul_sub_mul`,
  `Complex.tendsto_besselJ_nhds_zero`, `Complex.isBoundedUnder_besselJ_nhds_zero`,
  `Complex.besselJ_eq_cpow_mul_besselJEntire`, `Complex.besselJ_two_mul_cpow_one_div_two`,
  `Complex.measurable_besselJ`
* `Complex.besselJ_mul_ofReal`, `Complex.two_mul_div_mul_besselJ_const_mul`,
  `HasDerivAt.besselJ_const_mul_sub_one_of_add_one`, `Complex.hasDerivAt_besselJ_const_mul_ofReal`,
  `Complex.hasDerivAt_besselJ_const_mul_ofReal'`, `Complex.hasDerivAt_besselJ_intCast_const_mul`
* `Complex.integral_exp_I_mul_cos_mul_exp`, `Complex.integral_zero_two_pi_exp_I_mul_cos_mul_exp`,
  `Complex.integral_exp_mul_sub_mul_sin_mul_I`
* `Complex.integral_exp_mul_cos_mul_I`, `Complex.besselJ_zero_left_eq_integral`
* `Complex.integral_exp_re_mul_mul_I_mul_eq_integral_besselJ`

## References

* NIST *Digital Library of Mathematical Functions*, §§10.2, 10.9,
  <https://dlmf.nist.gov/10.2>, <https://dlmf.nist.gov/10.9>.
* G. N. Watson, *A Treatise on the Theory of Bessel Functions*, 2nd ed., Cambridge University
  Press, 1944, §2.2.
* `Complex.sqrt_mul_besselJ_two_div_mul_rpow` is adapted from `cpow_half_mul_besselJ_smirnov`
  in B. Braams, `lean-DLMF`, `DLMF/Airy/Generalized/OlverSmirnov.lean`,
  <https://github.com/bjbraams/lean-DLMF>.
-/

public section

noncomputable section

open scoped Nat Real

namespace Complex

/-! ### Power series -/

/-- `J_ν(z)` is the sum of its alternating power series
`∑ⱼ (-1)^j (z / 2)^(2 j + ν) / (j! Γ(j + ν + 1))` at every complex order `ν` and argument `z`,
including `z = 0` and the nonpositive integer poles of `Γ(j + ν + 1)` (DLMF 10.2.2). -/
theorem hasSum_besselJ (ν z : ℂ) :
    HasSum (fun j : ℕ => (-1) ^ j * (z / 2) ^ (2 * j + ν) / (j ! * Gamma (j + ν + 1)))
      (besselJ ν z) := by
  simpa [besselJ_def, neg_one_mul] using
    hasSum_cpow_mul_regularizedHGFun_zero_singleton (-1) ν (z / 2)

/-- For a natural order `n`, `J_n(z)` is the sum of its power series
`∑ⱼ (-1)^j (z / 2)^(2 j + n) / (j! (j + n)!)` at every `z ∈ ℂ`. -/
theorem hasSum_besselJ_natCast (n : ℕ) (z : ℂ) :
    HasSum (fun j : ℕ => (-1) ^ j * (z / 2) ^ (2 * j + n) / (j ! * (j + n)!))
      (besselJ n z) := by
  simpa only [← Nat.cast_ofNat (R := ℂ) (n := 2), ← Nat.cast_mul, ← Nat.cast_add, cpow_natCast,
    Gamma_nat_eq_factorial] using hasSum_besselJ (n : ℂ) z

/-- The bound `|J_ν(z)| ≤ |(z/2)^ν| / |Γ(ν + 1)| exp(|z|²/4)` for complex `z` and every complex
order with `Re ν ≥ 0`. -/
theorem norm_besselJ_le {ν : ℂ} (hν : 0 ≤ ν.re) (z : ℂ) :
    ‖besselJ ν z‖ ≤ ‖(z / 2) ^ ν‖ / ‖Gamma (ν + 1)‖ * Real.exp ((‖z‖ / 2) ^ 2) := by
  have h := norm_Gamma_mul_regularizedHGFun_zero_singleton_le (s := ν + 1) (by simpa using hν)
    (-(z / 2) ^ 2)
  have hΓ : 0 < ‖Gamma (ν + 1)‖ :=
    norm_pos_iff.2 (Gamma_ne_zero_of_re_pos (by rw [add_re, one_re]; positivity))
  rw [norm_mul, norm_neg, norm_pow, norm_div, norm_ofNat, ← le_div_iff₀' hΓ] at h
  rw [besselJ_def, norm_mul, div_mul_eq_mul_div, mul_div_assoc]
  gcongr

/-- The bound `|J_n(z)| ≤ (|z|/2)ⁿ / n! exp(|z|²/4)` for `n ∈ ℕ` and complex `z`. -/
theorem norm_besselJ_natCast_le (n : ℕ) (z : ℂ) :
    ‖besselJ n z‖ ≤ (‖z‖ / 2) ^ n / n ! * Real.exp ((‖z‖ / 2) ^ 2) := by
  simpa [Gamma_nat_eq_factorial] using norm_besselJ_le (ν := n) (by simp) z

/-- `J_0(z)` is the sum of its power series `∑ⱼ (-1)^j (z / 2)^(2 j) / (j!)^2` at every `z ∈ ℂ`. -/
theorem hasSum_besselJ_zero_left (z : ℂ) :
    HasSum (fun j : ℕ => (-1) ^ j * (z / 2) ^ (2 * j) / (j ! : ℂ) ^ 2)
      (besselJ 0 z) := by
  simpa only [Nat.cast_zero, add_zero, sq] using hasSum_besselJ_natCast 0 z

/-- The entire function `E_m(y) = ∑ₖ (-y/4)ᵏ / (2ᵐ k! Γ(m + k + 1))`, that is
`2⁻ᵐ ₀𝐅₁(; m + 1; -y/4)`, with `J_m(u) = uᵐ E_m(u²)` (`Complex.besselJ_eq_cpow_mul_besselJEntire`).
Unlike `J_m`, it is entire in its argument for every complex order `m`. -/
def besselJEntire (m y : ℂ) : ℂ :=
  regularizedHGFun 0 {m + 1} (-y / 4) / 2 ^ m

/-- `E_m(y)` is `2⁻ᵐ ₀𝐅₁(; m + 1; -y/4)`. -/
theorem besselJEntire_def (m y : ℂ) :
    besselJEntire m y = regularizedHGFun 0 {m + 1} (-y / 4) / 2 ^ m :=
  (rfl)

/-- The power series `E_m(y) = ∑ₖ (-y/4)ᵏ / (2ᵐ k! Γ(m + k + 1))`, which converges at every `y`,
including at the poles of `Γ(m + k + 1)`, where the term vanishes. -/
theorem hasSum_besselJEntire (m y : ℂ) :
    HasSum (fun k : ℕ => (-y / 4) ^ k / (2 ^ m * k ! * Gamma (m + k + 1)))
      (besselJEntire m y) := by
  refine ((hasSum_regularizedHGFun (a := 0) (b := {m + 1}) (by simp) (-y / 4)).div_const
    (2 ^ m)).congr_fun fun k => ?_
  rw [regularizedHGFunCoeff_zero_singleton, add_right_comm]
  ring

/-- `E_m(0) = 1 / (2ᵐ Γ(m + 1))`, which vanishes exactly when `m` is a negative integer. -/
@[simp]
theorem besselJEntire_zero_right (m : ℂ) : besselJEntire m 0 = (2 ^ m * Gamma (m + 1))⁻¹ := by
  rw [besselJEntire_def, neg_zero, zero_div, regularizedHGFun_zero,
    regularizedHGFunCoeff_zero_singleton]
  simp [div_eq_mul_inv, mul_comm]

/-- `E_m` is an entire function of its argument. -/
theorem differentiable_besselJEntire (m : ℂ) : Differentiable ℂ (besselJEntire m) :=
  ((differentiable_regularizedHGFun_of_card_le (by simp)).comp
    (differentiable_id.neg.div_const 4)).div_const _

/-- The derivative of `E_m` is `-E_{m+1}/2`. -/
theorem hasDerivAt_besselJEntire (m y : ℂ) :
    HasDerivAt (besselJEntire m) (-besselJEntire (m + 1) y / 2) y := by
  have hfun : besselJEntire m = fun y => regularizedHGFun 0 {m + 1} (-y / 4) / 2 ^ m :=
    funext (besselJEntire_def m)
  have h2 : (2 : ℂ) ^ m ≠ 0 := by simp [cpow_eq_zero_iff]
  rw [hfun]
  refine (((hasDerivAt_regularizedHGFun_zero_singleton (m + 1) (-y / 4)).comp y
    ((hasDerivAt_id y).neg.div_const 4)).div_const (2 ^ m)).congr_deriv ?_
  rw [besselJEntire_def, cpow_add _ _ two_ne_zero, cpow_one]
  field_simp
  ring

/-- The three-term recurrence of the entire Bessel function:
`E_ν(y) = 2 (ν + 1) E_{ν+1}(y) - y E_{ν+2}(y)`. -/
theorem besselJEntire_eq_mul_sub_mul (ν y : ℂ) :
    besselJEntire ν y = 2 * (ν + 1) * besselJEntire (ν + 1) y - y * besselJEntire (ν + 2) y := by
  have h2 : (2 : ℂ) ^ ν ≠ 0 := by simp [cpow_eq_zero_iff]
  rw [besselJEntire_def, besselJEntire_def, besselJEntire_def, cpow_add _ _ two_ne_zero,
    cpow_add _ _ two_ne_zero, cpow_one, cpow_ofNat, show ν + 2 + 1 = ν + 1 + 2 by ring,
    regularizedHGFun_zero_singleton_eq_mul_add_mul (ν + 1) (-y / 4)]
  field_simp
  ring

/-- `J_m(u) = uᵐ E_m(u²)` for every complex order `m` and every complex `u`. -/
theorem besselJ_eq_cpow_mul_besselJEntire (m u : ℂ) :
    besselJ m u = u ^ m * besselJEntire m (u ^ 2) := by
  have h2 : (2 : ℂ) ^ m ≠ 0 := by simp [cpow_eq_zero_iff]
  have hu : u ^ m = 2 ^ m * (u / 2) ^ m := by
    rw [← ofNat_mul_cpow, mul_div_cancel₀ _ two_ne_zero]
  rw [besselJ_def, besselJEntire_def, hu, show -u ^ 2 / 4 = -(u / 2) ^ 2 by ring]
  field_simp

open Filter Topology in
/-- For orders with positive real part, `J_ν(z)` tends to zero as `z → 0`. -/
theorem tendsto_besselJ_nhds_zero {ν : ℂ} (hν : 0 < ν.re) :
    Tendsto (besselJ ν) (𝓝 0) (𝓝 0) := by
  have hn : ν ≠ 0 := by rintro rfl; simp at hν
  have hp := (continuousAt_cpow_const_of_re_pos (z := 0) (Or.inl le_rfl) hν).tendsto
  have hc : Continuous fun z : ℂ ↦ besselJEntire ν (z ^ 2) :=
    (differentiable_besselJEntire ν).continuous.comp (by fun_prop)
  rw [funext (besselJ_eq_cpow_mul_besselJEntire ν)]
  simpa [zero_cpow hn] using hp.mul (hc.tendsto 0)

open Filter Topology in
/-- For orders with nonnegative real part, `J_ν` is bounded near the origin. -/
theorem isBoundedUnder_besselJ_nhds_zero {ν : ℂ} (hν : 0 ≤ ν.re) :
    IsBoundedUnder (· ≤ ·) (𝓝 0) (fun z ↦ ‖besselJ ν z‖) := by
  have hc : Continuous fun z : ℂ ↦ besselJEntire ν (z ^ 2) :=
    (differentiable_besselJEntire ν).continuous.comp (by fun_prop)
  obtain ⟨C, hC⟩ := (hc.norm.tendsto 0).isBoundedUnder_le
  refine ⟨Real.exp (π * |ν.im|) * C, eventually_map.2 ?_⟩
  have hz : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < 1 :=
    continuous_norm.continuousAt.eventually_lt_const (by simp)
  filter_upwards [eventually_map.1 hC, hz] with z hCz hz1
  rw [besselJ_eq_cpow_mul_besselJEntire, norm_mul]
  refine mul_le_mul ((norm_cpow_le_mul_exp _ _).trans ?_) hCz (norm_nonneg _) (by positivity)
  exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one (norm_nonneg _) hz1.le hν)

/-- `J_ν(2 √x) = x^{ν/2} ₀𝐅₁(; ν + 1; -x)` for every complex order `ν` and every complex `x`, with
the principal square root and principal powers: the principal square root halves the argument of
`x`, so the `ν`-th power of `√x` is `x^{ν/2}`. -/
theorem besselJ_two_mul_cpow_one_div_two (ν x : ℂ) :
    besselJ ν (2 * x ^ (1 / 2 : ℂ)) = x ^ (ν / 2) * regularizedHGFun 0 {ν + 1} (-x) := by
  have him : (log x * (1 / 2 : ℂ)).im = x.arg / 2 := by
    rw [mul_one_div, div_ofNat_im, log_im]
  have hpow : (x ^ (1 / 2 : ℂ)) ^ ν = x ^ (ν / 2) := by
    rw [← cpow_mul, one_div_mul_eq_div]
    · linarith [neg_pi_lt_arg x, Real.pi_pos]
    · linarith [arg_le_pi x, Real.pi_pos]
  simp only [besselJ_def]
  rw [mul_div_cancel_left₀ _ two_ne_zero, hpow, one_div, cpow_ofNat_inv_pow]

/-- `J_ν` is measurable on `ℂ` for every complex order `ν`, although it need not be continuous
across the cut of `zᵛ`. -/
@[fun_prop]
theorem measurable_besselJ (ν : ℂ) : Measurable (besselJ ν) := by
  rw [funext (besselJ_eq_cpow_mul_besselJEntire ν)]
  have hE := (differentiable_besselJEntire ν).continuous.measurable
  fun_prop

/-- For real `x > 0`, `m` and complex `ν`, with principal powers and the regularized series `₀𝐅₁`,
`x^{1/2} J_ν((2/m) x^{m/2}) = (1/m)^ν x^{(1+mν)/2} ₀𝐅₁(; ν + 1; −x^m/m²)`. -/
theorem sqrt_mul_besselJ_two_div_mul_rpow {m x : ℝ} (hx : 0 < x) (ν : ℂ) :
    ((√x : ℝ) : ℂ) * besselJ ν ((2 / m * x ^ (m / 2) : ℝ) : ℂ) =
      ((m⁻¹ : ℝ) : ℂ) ^ ν * (x : ℂ) ^ ((1 + m * ν) / 2) *
        regularizedHGFun 0 {ν + 1} (-((x ^ m / m ^ 2 : ℝ) : ℂ)) := by
  have hx0 : 0 ≤ x ^ (m / 2) := Real.rpow_nonneg hx.le _
  have h2 : ((2 / m * x ^ (m / 2) : ℝ) : ℂ) / 2 = ((x ^ (m / 2) * m⁻¹ : ℝ) : ℂ) := by
    push_cast
    ring
  have hsq : ((x ^ (m / 2) * m⁻¹ : ℝ) : ℂ) ^ 2 = ((x ^ m / m ^ 2 : ℝ) : ℂ) := by
    rw [← ofReal_pow, mul_pow, Real.rpow_div_two_sq hx.le m, inv_pow, div_eq_mul_inv]
  rw [besselJ_def]
  beta_reduce
  rw [h2, hsq, ofReal_mul, ofReal_mul_cpow hx0, ← cpow_mul_ofReal_nonneg hx.le,
    ofReal_sqrt_eq_cpow hx.le,
    show (1 + m * ν) / 2 = (1 / 2 : ℂ) + ((m / 2 : ℝ) : ℂ) * ν by push_cast; ring,
    cpow_add _ _ (ofReal_ne_zero.mpr hx.ne')]
  ring

/-- For `m, x > 0` and real `ν, K`, Smirnov's prefactor cancels the inverse power of `m`,
giving `m^ν K √x J_ν((2/m) x^{m/2}) = K x^{(1+mν)/2} 𝐅(ν + 1; −x^m/m²)`. -/
theorem rpow_mul_mul_sqrt_mul_besselJ_two_div_mul_rpow
    {m x : ℝ} (hm : 0 < m) (hx : 0 < x) (ν K : ℝ) :
    ((m ^ ν * K * √x : ℝ) : ℂ) * besselJ ν ((2 / m * x ^ (m / 2) : ℝ) : ℂ) =
      (K : ℂ) * ((x : ℂ) ^ ((1 + (m : ℂ) * ν) / 2) *
        regularizedHGFun 0 {(ν : ℂ) + 1} (-((x ^ m / m ^ 2 : ℝ) : ℂ))) := by
  rw [ofReal_mul _ √x, mul_assoc, sqrt_mul_besselJ_two_div_mul_rpow hx, ofReal_mul,
    ofReal_cpow hm.le]
  calc
    _ = ((m : ℂ) ^ (ν : ℂ) * ((m⁻¹ : ℝ) : ℂ) ^ (ν : ℂ)) *
        (K * ((x : ℂ) ^ ((1 + (m : ℂ) * ν) / 2) *
          regularizedHGFun 0 {(ν : ℂ) + 1} (-((x ^ m / m ^ 2 : ℝ) : ℂ)))) := by ring
    _ = _ := by rw [TauCeti.ofReal_cpow_mul_ofReal_inv_cpow hm, one_mul]

/-! ### The function `t ↦ J_ν(at)` of a real variable -/

/-- For real `t ≥ 0` and every complex `a`, `J_ν(at) = a^ν t^ν E_ν(a² t²)` with the entire
function `E_ν = besselJEntire ν`. -/
theorem besselJ_mul_ofReal (ν a : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    besselJ ν (a * t) = a ^ ν * (t : ℂ) ^ ν * besselJEntire ν (a ^ 2 * (t : ℂ) ^ 2) := by
  rw [besselJ_eq_cpow_mul_besselJEntire, mul_ofReal_cpow a ht, mul_pow]

/-- The recurrence `(2ν/z) J_ν(az) = a (J_{ν−1}(az) + J_{ν+1}(az))` for `z ≠ 0` and every `a`. -/
theorem two_mul_div_mul_besselJ_const_mul (ν a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    2 * (ν / z) * besselJ ν (a * z) =
      a * (besselJ (ν - 1) (a * z) + besselJ (ν + 1) (a * z)) := by
  rw [show 2 * (ν / z) * besselJ ν (a * z) = 2 * ν * besselJ ν (a * z) / z by ring,
    two_mul_self_mul_besselJ]
  field_simp

section Scaled

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]

/-- For an integer order `n`, the function `w ↦ J_n(aw)` has derivative
`(a/2) (J_{n−1}(az) − J_{n+1}(az))` at every `z`. -/
theorem hasDerivAt_besselJ_intCast_const_mul (n : ℤ) (a : ℂ) (z : 𝕜) :
    HasDerivAt (fun w => besselJ n (a * algebraMap 𝕜 ℂ w))
      (a / 2 * (besselJ (n - 1) (a * algebraMap 𝕜 ℂ z) -
        besselJ (n + 1) (a * algebraMap 𝕜 ℂ z))) z := by
  have hid : HasDerivAt (algebraMap 𝕜 ℂ) 1 z := by
    simpa only [coe_algebraMapCLM, map_one] using (algebraMapCLM 𝕜 ℂ).hasDerivAt (x := z)
  refine ((analyticAt_besselJ_int n _).differentiableAt.hasDerivAt.comp z
    (hid.const_mul a)).congr_deriv ?_
  rw [mul_one]
  linear_combination a / 2 * two_mul_deriv_besselJ_int n (a * algebraMap 𝕜 ℂ z)

/-- The formula `(ν/z) J_ν(az) − a J_{ν+1}(az)` for the derivative of `w ↦ J_ν(aw)` at `z`
implies the formula `a J_{ν−1}(az) − (ν/z) J_ν(az)`. This includes `z = 0`, where `ν/z = 0` by
convention. -/
theorem _root_.HasDerivAt.besselJ_const_mul_sub_one_of_add_one {ν a : ℂ} {z : 𝕜}
    (h : HasDerivAt (fun w => besselJ ν (a * algebraMap 𝕜 ℂ w))
      (ν / algebraMap 𝕜 ℂ z * besselJ ν (a * algebraMap 𝕜 ℂ z) -
        a * besselJ (ν + 1) (a * algebraMap 𝕜 ℂ z)) z) :
    HasDerivAt (fun w => besselJ ν (a * algebraMap 𝕜 ℂ w))
      (a * besselJ (ν - 1) (a * algebraMap 𝕜 ℂ z) -
        ν / algebraMap 𝕜 ℂ z * besselJ ν (a * algebraMap 𝕜 ℂ z)) z := by
  refine h.congr_deriv ?_
  rcases eq_or_ne z 0 with rfl | hz
  · -- at `0` both formulas vanish unless `ν = ±1`, and then the derivative is known
    have key (n : ℤ) (hn : ν = n) : a * (besselJ (ν - 1) 0 + besselJ (ν + 1) 0) = 0 := by
      subst hn
      have h' := (hasDerivAt_besselJ_intCast_const_mul n a (0 : 𝕜)).unique h
      simp only [map_zero, mul_zero, div_zero, zero_mul, zero_sub] at h'
      linear_combination 2 * h'
    have h0 : a * (besselJ (ν - 1) 0 + besselJ (ν + 1) 0) = 0 := by
      by_cases h₁ : ν - 1 = 0
      · exact key 1 (by simpa using sub_eq_zero.1 h₁)
      by_cases h₂ : ν + 1 = 0
      · exact key (-1) (by simpa using eq_neg_of_add_eq_zero_left h₂)
      · simp [besselJ_zero, h₁, h₂]
    simp only [map_zero, mul_zero, div_zero, zero_mul, zero_sub, sub_zero]
    linear_combination -h0
  · linear_combination two_mul_div_mul_besselJ_const_mul ν a
      ((map_ne_zero (algebraMap 𝕜 ℂ)).2 hz)

end Scaled

open Filter Set in
/-- For every complex `a`, the function `t ↦ J_ν(at)` of a real variable has derivative
`(ν/t) J_ν(at) − a J_{ν+1}(at)` at every `t ≠ 0`. There is no condition on `at` relative to the cut
of `J_ν`: along the real half-lines `t > 0` and `t < 0` the principal power `(at)^ν` is a constant
multiple of `|t|^ν`. -/
theorem hasDerivAt_besselJ_const_mul_ofReal (ν a : ℂ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ => besselJ ν (a * s))
      (ν / t * besselJ ν (a * t) - a * besselJ (ν + 1) (a * t)) t := by
  have key (a : ℂ) {t : ℝ} (ht : 0 < t) : HasDerivAt (fun s : ℝ => besselJ ν (a * s))
      (ν / t * besselJ ν (a * t) - a * besselJ (ν + 1) (a * t)) t := by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    have hp := (hasDerivAt_id' (t : ℂ)).cpow_const (c := ν) (Or.inl ht)
    have hE := (hasDerivAt_besselJEntire ν (a ^ 2 * (t : ℂ) ^ 2)).comp (t : ℂ)
      ((hasDerivAt_pow 2 (t : ℂ)).const_mul (a ^ 2))
    have h := ((hp.const_mul (a ^ ν)).mul hE).comp_ofReal
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds ht] with s hs
      exact besselJ_mul_ofReal ν a (le_of_lt hs)
    · have ha : a * a ^ (ν + 1) = a ^ 2 * a ^ ν := by
        rcases eq_or_ne a 0 with rfl | ha
        · simp
        · rw [cpow_add _ _ ha, cpow_one]
          ring
      rw [besselJ_mul_ofReal ν a ht.le, besselJ_mul_ofReal (ν + 1) a ht.le, cpow_sub _ _ ht0,
        cpow_add (x := (t : ℂ)) _ _ ht0, cpow_one]
      simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      generalize besselJEntire (ν + 1) (a ^ 2 * (t : ℂ) ^ 2) = E
      field_simp
      linear_combination (t : ℂ) ^ ν * (t : ℂ) ^ 2 * E * ha
  rcases ht.lt_or_gt with ht | ht
  · have h := (key (-a) (neg_pos.2 ht)).scomp t (hasDerivAt_neg t)
    refine (h.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
    · simp
    · simp [sub_eq_add_neg, div_neg]
  · exact key a ht

/-- For every complex `a`, the function `t ↦ J_ν(at)` of a real variable has derivative
`a J_{ν−1}(at) − (ν/t) J_ν(at)` at every `t ≠ 0`. -/
theorem hasDerivAt_besselJ_const_mul_ofReal' (ν a : ℂ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ => besselJ ν (a * s))
      (a * besselJ (ν - 1) (a * t) - ν / t * besselJ ν (a * t)) t := by
  have h := (hasDerivAt_besselJ_const_mul_ofReal ν a ht).besselJ_const_mul_sub_one_of_add_one
  simpa only [coe_algebraMap] using h

/-! ### Circle-integral representations -/

/-- **Full-period Hansen–Bessel integral.** For every complex argument `z` and integer order `n`,
`∫_{-π}^{π} e^{i z cos θ} e^{i n θ} dθ = 2 π i^n J_n(z)`. -/
theorem integral_exp_I_mul_cos_mul_exp (z : ℂ) (n : ℤ) :
    ∫ θ in -π..π, exp (I * z * Real.cos θ) * exp (n * θ * I) =
      2 * π * I ^ n * besselJ n z := by
  have hsym : I ^ n * besselJ n z = I ^ n.natAbs * besselJ n.natAbs z := by
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · simp
    · rw [Int.cast_neg, besselJ_neg_int, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast]
      have hI : I ^ (-(m : ℤ)) * (-1 : ℂ) ^ (m : ℤ) = I ^ m := by
        simp [← inv_pow, ← mul_pow]
      linear_combination besselJ m z * hI
  rw [mul_assoc, hsym, ← mul_assoc]
  refine (hasSum_pow_div_factorial_integral_exp_mul_cos_mul_cexp (I * z) n).unique ?_
  convert (hasSum_besselJ_natCast n.natAbs z).mul_left (2 * (π : ℂ) * I ^ n.natAbs) using 2 with l
  have hdiv : I * z / 2 = I * (z / 2) := mul_div_assoc I z 2
  have hI : I ^ (2 * l + n.natAbs) = (-1) ^ l * I ^ n.natAbs := by
    rw [pow_add, pow_mul, I_sq]
  rw [hdiv, mul_pow, hI]
  ring

/-- Over `[0, 2π]`, `∫_0^{2π} e^{i z cos θ} e^{i n θ} dθ = 2 π i^n J_n(z)`. -/
theorem integral_zero_two_pi_exp_I_mul_cos_mul_exp (z : ℂ) (n : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, exp (I * z * Real.cos θ) * exp (n * θ * I) =
      2 * π * I ^ n * besselJ n z := by
  have hper : Function.Periodic (fun θ : ℝ => exp (I * z * Real.cos θ) * exp (n * θ * I))
      (2 * π) := by
    intro θ
    have hexp : exp (n * ((θ + 2 * π : ℝ) : ℂ) * I) = exp (n * θ * I) := by
      have hsplit : (n : ℂ) * ((θ + 2 * π : ℝ) : ℂ) * I = n * θ * I + n * (2 * π * I) := by
        push_cast
        ring
      rw [hsplit, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    simp only [Real.cos_periodic θ, hexp]
  have hpi : -π + 2 * π = π := by ring
  have hshift := hper.intervalIntegral_add_eq 0 (-π)
  rw [zero_add, hpi, integral_exp_I_mul_cos_mul_exp] at hshift
  exact hshift

/-- **Bessel's integral in phase form.** For every integer order `n` and complex argument `z`,
`∫₀^{2π} e^{i(nθ − z sin θ)} dθ = 2π J_n(z)`. It follows from
`∫_{−π}^{π} e^{iz cos θ} e^{inθ} dθ = 2π iⁿ J_n(z)` by the shift `θ ↦ θ + π/2`. -/
theorem integral_exp_mul_sub_mul_sin_mul_I (n : ℤ) (z : ℂ) :
    ∫ θ in (0 : ℝ)..2 * π, exp ((n * θ - z * Real.sin θ) * I) = 2 * π * besselJ n z := by
  have hper : Function.Periodic (fun θ : ℝ => exp ((n * θ - z * Real.sin θ) * I)) (2 * π) :=
    fun θ => by
      have h : ((n : ℂ) * ((θ + 2 * π : ℝ) : ℂ) - z * Real.sin (θ + 2 * π)) * I =
          (n * θ - z * Real.sin θ) * I + n * (2 * π * I) := by
        rw [Real.sin_add_two_pi]
        push_cast
        ring
      simp only [h, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  -- At `θ + π/2` the Hansen–Bessel integrand is `iⁿ` times the phase integrand at `θ`.
  have hshift (θ : ℝ) : exp (I * z * Real.cos (θ + π / 2)) * exp (n * ((θ + π / 2 : ℝ)) * I) =
      I ^ n * exp ((n * θ - z * Real.sin θ) * I) := by
    have hI : exp (n * ((π / 2 : ℝ) : ℂ) * I) = I ^ n := by
      rw [mul_assoc, exp_intCast_mul, ofReal_div, ofReal_ofNat, exp_pi_div_two_mul_I]
    rw [Real.cos_add_pi_div_two, ← hI, ← exp_add, ← exp_add]
    congr 1
    push_cast
    ring
  -- The shift by `π/2` maps `[−3π/2, π/2]` onto `[−π, π]`.
  have hlo : -(3 * π / 2) + π / 2 = -π := by ring
  have hhi : π / 2 + π / 2 = π := by ring
  have h := intervalIntegral.integral_comp_add_right
    (fun θ : ℝ => exp (I * z * Real.cos θ) * exp (n * θ * I)) (π / 2) (a := -(3 * π / 2))
    (b := π / 2)
  rw [hlo, hhi, integral_exp_I_mul_cos_mul_exp] at h
  simp only [hshift, intervalIntegral.integral_const_mul] at h
  -- By periodicity, the integral over `[0, 2π]` equals the one over `[−3π/2, π/2]`.
  have hend : -(3 * π / 2) + 2 * π = π / 2 := by ring
  have hp := hper.intervalIntegral_add_eq 0 (-(3 * π / 2))
  rw [zero_add, hend] at hp
  rw [hp]
  exact mul_left_cancel₀ (zpow_ne_zero n I_ne_zero) (by rw [h]; ring)

/-- **Bessel's integral for `J₀`, symmetric form.** For every complex `a`,
`∫_{-π}^{π} e^{i a cos θ} dθ = 2π J₀(a)`. -/
theorem integral_exp_mul_cos_mul_I (a : ℂ) :
    ∫ θ in -π..π, exp (a * Real.cos θ * I) = 2 * π * besselJ 0 a := by
  simpa only [Int.cast_zero, zero_mul, exp_zero, mul_one, zpow_zero, mul_comm I a,
    mul_right_comm a I] using integral_exp_I_mul_cos_mul_exp a 0

/-- **Bessel's integral for `J₀`.** For every complex `a`,
`J₀(a) = (2π)⁻¹ ∫₀^{2π} e^{i a cos θ} dθ` (DLMF 10.9.1). -/
theorem besselJ_zero_left_eq_integral (a : ℂ) :
    besselJ 0 a = (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, exp (a * Real.cos θ * I) := by
  have h2pi : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h := integral_zero_two_pi_exp_I_mul_cos_mul_exp a 0
  simp only [Int.cast_zero, zero_mul, exp_zero, mul_one, zpow_zero, mul_comm I a,
    mul_right_comm a I] at h
  rw [h, inv_mul_cancel_left₀ h2pi]

/-! ### Plane integrals of radial plane waves -/

open MeasureTheory Set in
/-- **Plane integrals of radial plane waves.** If the plane wave `e^{i k(|z|) Re z}`, with a
frequency `k(|z|)` depending on the distance to the origin, times a radial weight `h(|z|)` is
integrable on `ℂ`, then its integral is `2π ∫₀^∞ J₀(r k(r)) h(r) r dr`. For constant `k` this is
the two-dimensional Fourier transform of a radial function, a Hankel transform of order zero. -/
theorem integral_exp_re_mul_mul_I_mul_eq_integral_besselJ {k h : ℝ → ℂ}
    (hint : Integrable fun z : ℂ => exp (z.re * k ‖z‖ * I) * h ‖z‖) :
    ∫ z : ℂ, exp (z.re * k ‖z‖ * I) * h ‖z‖ =
      2 * π * ∫ r in Ioi (0 : ℝ), r • (besselJ 0 (r * k r) * h r) := by
  rw [hint.integral_eq_integral_circleMap 0, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  -- On the circle of radius `r`, the integrand is Bessel's integrand `e^{i (r k(r)) cos θ}`.
  have hcirc (θ : ℝ) : exp ((circleMap 0 r θ).re * k ‖circleMap 0 r θ‖ * I) *
      h ‖circleMap 0 r θ‖ = exp (r * k r * Real.cos θ * I) * h r := by
    rw [norm_circleMap_zero, abs_of_pos hr, circleMap_zero]
    congr 2
    simp
    ring
  simp only [hcirc, intervalIntegral.integral_mul_const, integral_exp_mul_cos_mul_I, real_smul]
  ring

end Complex
