/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Reflection
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.OneAddSq
import TauCeti.Analysis.SpecialFunctions.Integrals.ComplexPower
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Damped
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Integral.CpowLaplace
import TauCeti.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds

/-!
# Oscillatory integrals for the Gamma function

The cosine and sine integrals of Euler (DLMF 5.9.6–5.9.7): for complex `z`,

* `∫₀^R t^(z-1) cos t dt → Γ(z) cos(π z / 2)` as `R → ∞`, for `0 < Re z < 1`;
* `∫₀^R t^(z-1) sin t dt → π / (2 Γ(1 - z) cos(π z / 2))` as `R → ∞`, for `-1 < Re z < 1`.

At infinity the cosine integral converges conditionally throughout its strip. The sine integral
converges absolutely for `-1 < Re z < 0` and conditionally for `0 ≤ Re z < 1`. Both are stated
as limits of finite integrals.

The sine form is DLMF's `Γ(z) sin(π z / 2)` with the removable singularity at
`z = 0` written out: by the reflection formula the two agree for `z ≠ 0`, and at `z = 0` the limit
is Dirichlet's `π / 2`, whereas `Γ(0) = 0` in Mathlib. All powers are principal powers of
nonnegative real bases.

The generalized Fresnel integrals follow by substituting `u = t^p` for real `p > 1`. For integers
`n ≥ 2` (DLMF 5.9.8–5.9.9), `∫₀^R cos(tⁿ) dt → Γ(1 + 1/n) cos(π / (2n))` and
`∫₀^R sin(tⁿ) dt → Γ(1 + 1/n) sin(π / (2n))`.

For `Re z < 1` and `t > 0` the power `t^(z-1)` is a Gamma mixture of exponentials,
`t^(z-1) = Γ(1 - z)⁻¹ ∫₀^∞ s^(-z) e^(-ts) ds`
(`Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos` with `s = 1 - z`).
Exchanging the integrals over `(0, R)` and `(0, ∞)` by `Complex.integral_Ioi_cpow_neg_smul`
leaves the damped integrals `∫₀^R e^(-ts) cos t dt` and
`∫₀^R e^(-ts) sin t dt`, which are elementary. Dominated convergence as `R → ∞` leaves the Mellin
transforms `∫₀^∞ s^(a-1) / (1 + s²) ds = π / (2 sin(π a / 2))` at `a = 2 - z` and `a = 1 - z`.

## Main results

* `Complex.tendsto_integral_cpow_mul_cos`: DLMF 5.9.6.
* `Complex.tendsto_integral_cpow_mul_sin`: DLMF 5.9.7.
* `Complex.tendsto_integral_cos_rpow_sin_rpow`: the limits for real exponents `p > 1`.
* `Complex.tendsto_integral_cos_pow_sin_pow`: DLMF 5.9.8–5.9.9.

## References

* NIST Digital Library of Mathematical Functions, §5.9, <https://dlmf.nist.gov/5.9>.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Ch. 1, Ex. 19, p. 50.
* The proof is adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
  file `DLMF/Gamma/IntegralRepresentations/PrymAndOscillatory.lean`, where the exponent is real.
-/

public section

open Filter MeasureTheory Set

open scoped Real Topology

namespace Complex

/-- For `R ≥ 1`, `s > 0` and `|q| ≤ s + 1`, the tail term `s^(-z) e^(-Rs) q / (1 + s²)` is bounded
by `e^(-s) s^(2 - Re z - 1) + e^(-s) s^(1 - Re z - 1)`, a sum of two Gamma integrands. -/
private theorem norm_cpow_neg_mul_exp_neg_mul_div_le (z : ℂ) {R s q : ℝ} (hR : 1 ≤ R)
    (hs : 0 < s) (hq : |q| ≤ s + 1) :
    ‖(s : ℂ) ^ (-z) * ((Real.exp (-(R * s)) * q / (1 + s ^ 2) : ℝ) : ℂ)‖ ≤
      Real.exp (-s) * s ^ (2 - z.re - 1) + Real.exp (-s) * s ^ (1 - z.re - 1) := by
  have he : Real.exp (-(R * s)) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by nlinarith)
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hs, neg_re, norm_real, Real.norm_eq_abs,
    abs_div, abs_mul, Real.abs_exp, abs_of_pos (by positivity : (0 : ℝ) < 1 + s ^ 2),
    show 2 - z.re - 1 = -z.re + 1 by ring, Real.rpow_add hs, Real.rpow_one,
    show 1 - z.re - 1 = -z.re by ring]
  calc s ^ (-z.re) * (Real.exp (-(R * s)) * |q| / (1 + s ^ 2))
      ≤ s ^ (-z.re) * (Real.exp (-s) * (s + 1)) := by
        gcongr
        exact (div_le_self (by positivity) (by nlinarith)).trans
          (mul_le_mul he hq (abs_nonneg _) (Real.exp_pos _).le)
    _ = _ := by ring

/-- Dominated convergence for `∫₀^∞ s^(-z) K_R(s) ds` as `R → ∞` for `Re z < 1`,
with `s ↦ q s R` measurable for each `R` and
`K_R(s) = (p s - e^(-Rs) q s R) / (1 + s²)` with `|q s R| ≤ s + 1` for `s > 0`. If
`s^(-z) p s / (1 + s²)` is not integrable on `(0, ∞)`, then neither is `s^(-z) K_R(s)` for
`R ≥ 1`, and both sides are `0`. -/
private theorem tendsto_integral_cpow_neg_mul_kernel {z : ℂ} (hz : z.re < 1) (p : ℝ → ℝ)
    {q : ℝ → ℝ → ℝ} (hq : ∀ R, Measurable fun s ↦ q s R)
    (hqb : ∀ s R, 0 < s → |q s R| ≤ s + 1) :
    Tendsto (fun R : ℝ ↦ ∫ s in Ioi (0 : ℝ),
        (s : ℂ) ^ (-z) * (((p s - Real.exp (-(R * s)) * q s R) / (1 + s ^ 2) : ℝ) : ℂ)) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (-z) * ((p s / (1 + s ^ 2) : ℝ) : ℂ))) := by
  set x := z.re
  set P : ℝ → ℂ := fun s ↦ (s : ℂ) ^ (-z) * ((p s / (1 + s ^ 2) : ℝ) : ℂ)
  set Q : ℝ → ℝ → ℂ := fun R s ↦
    (s : ℂ) ^ (-z) * ((Real.exp (-(R * s)) * q s R / (1 + s ^ 2) : ℝ) : ℂ)
  have hPQ (R : ℝ) : (fun s : ℝ ↦ (s : ℂ) ^ (-z) *
      (((p s - Real.exp (-(R * s)) * q s R) / (1 + s ^ 2) : ℝ) : ℂ)) = fun s ↦ P s - Q R s := by
    funext s
    simp only [P, Q]
    push_cast
    ring
  simp_rw [hPQ]
  -- `Q R` is dominated by `s^(-x) e^(-s) (s + 1)` for `R ≥ 1`.
  set B : ℝ → ℝ := fun s ↦ Real.exp (-s) * s ^ (2 - x - 1) + Real.exp (-s) * s ^ (1 - x - 1)
  have hB : IntegrableOn B (Ioi 0) := (Real.GammaIntegral_convergent (by linarith)).add
    (Real.GammaIntegral_convergent (by linarith))
  have hQb (R : ℝ) (hR : 1 ≤ R) (s : ℝ) (hs : 0 < s) : ‖Q R s‖ ≤ B s :=
    norm_cpow_neg_mul_exp_neg_mul_div_le z hR hs (hqb s R hs)
  have hQm (R : ℝ) : Measurable (Q R) := by
    have := hq R
    fun_prop
  have hQi (R : ℝ) (hR : 1 ≤ R) : IntegrableOn (Q R) (Ioi 0) :=
    hB.mono' (hQm R).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall (hQb R hR)))
  by_cases hP : IntegrableOn P (Ioi 0)
  · refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖P s‖ + B s)
      (.of_forall fun R ↦ hP.aestronglyMeasurable.sub (hQm R).aestronglyMeasurable) ?_
      (hP.norm.add hB) ?_
    · filter_upwards [eventually_ge_atTop 1] with R hR
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      exact (norm_sub_le _ _).trans (add_le_add_right (hQb R hR s hs) _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have hexp : Tendsto (fun R ↦ Real.exp (-(R * s))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hs)
      have hbdd : Tendsto (fun R ↦ Real.exp (-(R * s)) * q s R) atTop (𝓝 0) :=
        hexp.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le (a := s + 1)
          (Eventually.of_forall fun R ↦ by simpa [Real.norm_eq_abs] using hqb s R hs))
      have h := ((continuous_ofReal.tendsto _).comp (hbdd.div_const (1 + s ^ 2))).const_mul
        ((s : ℂ) ^ (-z))
      simpa [P, Q] using (tendsto_const_nhds (x := P s)).sub h
  · rw [integral_undef hP]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with R hR
    refine (integral_undef fun h ↦ hP ?_).symm
    exact (h.add (hQi R hR)).congr (.of_forall fun s ↦ by simp)

/-- **Euler's cosine integral** (DLMF 5.9.6): for `0 < Re z < 1`,
`∫₀^R t^(z-1) cos t dt → Γ(z) cos(π z / 2)` as `R → ∞`. -/
theorem tendsto_integral_cpow_mul_cos {z : ℂ} (h₀ : 0 < z.re) (h₁ : z.re < 1) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, (t : ℂ) ^ (z - 1) * Real.cos t) atTop
      (𝓝 (Gamma z * cos (π * z / 2))) := by
  have hM : ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (-z) * ((s / (1 + s ^ 2) : ℝ) : ℂ) =
      π / (2 * sin (π * z / 2)) := by
    have h := integral_cpow_mul_inv_one_add_sq (s := 2 - z) (by simp; linarith) (by simp; linarith)
    rw [show (π : ℂ) * (2 - z) / 2 = π - π * z / 2 by ring, sin_pi_sub] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [show 2 - z - 1 = -z + 1 by ring, cpow_add _ _ (ofReal_ne_zero.2 hs.ne'), cpow_one]
    push_cast
    ring
  have hlim := tendsto_integral_cpow_neg_mul_kernel h₁ (fun s ↦ s)
    (q := fun s R ↦ s * Real.cos R - Real.sin R) (fun _ ↦ by fun_prop)
    (fun s R hs ↦ by
      simpa [abs_of_pos hs, sub_eq_add_neg] using Real.abs_mul_cos_add_mul_sin_le s (-1) R)
  rw [hM] at hlim
  rw [Gamma_mul_cos_pi_mul_div_two (z := z) fun n hn ↦
    TauCeti.ne_intCast_of_mem_Ioo_zero_one ⟨h₀, h₁⟩ n (by simp [hn])]
  refine (hlim.const_mul _).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  have hint := intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := R)
    (r := z - 1) (by simpa using h₀)
  simpa only [smul_eq_mul, real_smul, ← ofReal_mul, intervalIntegral.integral_ofReal,
    Real.integral_exp_neg_mul_mul_cos] using
    (intervalIntegral_cpow_smul_eq_inv_Gamma_smul_integral_Ioi h₁ hR
      (g := fun t ↦ (Real.cos t : ℂ))
      (hint.mul_continuousOn (continuous_ofReal.comp Real.continuous_cos).continuousOn).1).symm

/-- **Euler's sine integral** (DLMF 5.9.7): for `-1 < Re z < 1`,
`∫₀^R t^(z-1) sin t dt → π / (2 Γ(1 - z) cos(π z / 2))` as `R → ∞`. For `z ≠ 0` the limit is
`Γ(z) sin(π z / 2)`, and at `z = 0` it is `π / 2`. -/
theorem tendsto_integral_cpow_mul_sin {z : ℂ} (h₀ : -1 < z.re) (h₁ : z.re < 1) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, (t : ℂ) ^ (z - 1) * Real.sin t) atTop
      (𝓝 (π / (2 * Gamma (1 - z) * cos (π * z / 2)))) := by
  have hM : ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (-z) * ((1 / (1 + s ^ 2) : ℝ) : ℂ) =
      π / (2 * cos (π * z / 2)) := by
    have h := integral_cpow_mul_inv_one_add_sq (s := 1 - z) (by simp; linarith) (by simp; linarith)
    rw [show (π : ℂ) * (1 - z) / 2 = π / 2 - π * z / 2 by ring, sin_pi_div_two_sub] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [show 1 - z - 1 = -z by ring]
    push_cast
    ring
  have hlim := tendsto_integral_cpow_neg_mul_kernel h₁ (fun _ ↦ 1)
    (q := fun s R ↦ s * Real.sin R + Real.cos R) (fun _ ↦ by fun_prop)
    (fun s R hs ↦ by
      simpa [abs_of_pos hs, add_comm] using Real.abs_mul_cos_add_mul_sin_le 1 s R)
  rw [hM] at hlim
  rw [show (π : ℂ) / (2 * Gamma (1 - z) * cos (π * z / 2)) =
    (Gamma (1 - z))⁻¹ * (π / (2 * cos (π * z / 2))) by ring]
  refine (hlim.const_mul _).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * Real.sin t) (Ioc 0 R) := by
    refine (TauCeti.intervalIntegral.intervalIntegrable_of_norm_le_mul_sub_rpow_right
      (K := 1) h₀ hR (by fun_prop) ?_).1
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1, norm_real, Real.norm_eq_abs, sub_re,
      one_re, one_mul, sub_zero]
    calc
      _ ≤ t ^ (z.re - 1) * t := mul_le_mul_of_nonneg_left
        (by simpa [abs_of_pos ht.1] using Real.abs_sin_le_abs (x := t))
        (Real.rpow_nonneg ht.1.le _)
      _ = _ := by rw [Real.rpow_sub_one ht.1.ne', div_mul_cancel₀ _ ht.1.ne']
  simpa only [smul_eq_mul, real_smul, ← ofReal_mul, intervalIntegral.integral_ofReal,
    Real.integral_exp_neg_mul_mul_sin] using
    (intervalIntegral_cpow_smul_eq_inv_Gamma_smul_integral_Ioi h₁ hR
      (g := fun t ↦ (Real.sin t : ℂ)) hint).symm

/-- **The generalized Fresnel integrals** (real exponents): for `p > 1`,
`∫₀^R cos(t^p) dt → Γ(1 + 1/p) cos(π / (2p))` and `∫₀^R sin(t^p) dt → Γ(1 + 1/p) sin(π / (2p))` as
`R → ∞`. -/
theorem tendsto_integral_cos_rpow_sin_rpow {p : ℝ} (hp : 1 < p) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, Real.cos (t ^ p)) atTop
        (𝓝 (Real.Gamma (1 + 1 / p) * Real.cos (π / (2 * p)))) ∧
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, Real.sin (t ^ p)) atTop
        (𝓝 (Real.Gamma (1 + 1 / p) * Real.sin (π / (2 * p)))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set x : ℝ := 1 / p with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := (div_lt_one hp0).2 hp
  have hΓ : Real.Gamma (1 + 1 / p) = p⁻¹ * Real.Gamma x := by
    rw [add_comm, Real.Gamma_add_one hx0.ne', hx, one_div]
  have harg : π / (2 * p) = π * x / 2 := by rw [hx]; ring
  rw [hΓ, harg]
  constructor
  · have h := tendsto_integral_rpow_mul_of_cpow (x := x) (g := Real.cos)
      (tendsto_integral_cpow_mul_cos (z := x) (by simpa using hx0) (by simpa using hx1))
    have hv : Gamma (x : ℂ) * cos (π * (x : ℂ) / 2) =
        ((Real.Gamma x * Real.cos (π * x / 2) : ℝ) : ℂ) := by
      simp only [ofReal_mul, ofReal_div, ofReal_cos, ofReal_ofNat, Gamma_ofReal]
    rw [hv, ofReal_re] at h
    simpa only [smul_eq_mul, mul_assoc] using
      TauCeti.intervalIntegral.tendsto_integral_comp_rpow hp0 h
  · have h := tendsto_integral_rpow_mul_of_cpow (x := x) (g := Real.sin)
      (tendsto_integral_cpow_mul_sin (z := x) (by simp; linarith) (by simpa using hx1))
    have hv : Gamma (x : ℂ) * sin (π * (x : ℂ) / 2) =
        ((Real.Gamma x * Real.sin (π * x / 2) : ℝ) : ℂ) := by
      simp only [ofReal_mul, ofReal_div, ofReal_sin, ofReal_ofNat, Gamma_ofReal]
    rw [← Gamma_mul_sin_pi_mul_div_two (z := x) (fun m hm ↦
      TauCeti.ne_intCast_of_mem_Ioo_zero_one ⟨hx0, hx1⟩ m (by exact_mod_cast hm)), hv,
      ofReal_re] at h
    simpa only [smul_eq_mul, mul_assoc] using
      TauCeti.intervalIntegral.tendsto_integral_comp_rpow hp0 h

/-- **The generalized Fresnel integrals** (DLMF 5.9.8–5.9.9): for `n ≥ 2`,
`∫₀^R cos(tⁿ) dt → Γ(1 + 1/n) cos(π / (2n))` and `∫₀^R sin(tⁿ) dt → Γ(1 + 1/n) sin(π / (2n))` as
`R → ∞`. -/
theorem tendsto_integral_cos_pow_sin_pow {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, Real.cos (t ^ n)) atTop
        (𝓝 (Real.Gamma (1 + 1 / n) * Real.cos (π / (2 * n)))) ∧
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, Real.sin (t ^ n)) atTop
        (𝓝 (Real.Gamma (1 + 1 / n) * Real.sin (π / (2 * n)))) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  simpa only [Real.rpow_natCast] using tendsto_integral_cos_rpow_sin_rpow hn'

end Complex
