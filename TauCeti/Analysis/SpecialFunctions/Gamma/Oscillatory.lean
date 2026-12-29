/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.OneAddSq
import TauCeti.Analysis.SpecialFunctions.Integrals.ComplexPower
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Damped
import TauCeti.MeasureTheory.Integral.CpowLaplace
import TauCeti.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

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

The generalized Fresnel integrals (DLMF 5.9.8–5.9.9) follow by the substitution `u = tⁿ`: for
`n ≥ 2`, `∫₀^R cos(tⁿ) dt → Γ(1 + 1/n) cos(π / (2n))` and
`∫₀^R sin(tⁿ) dt → Γ(1 + 1/n) sin(π / (2n))`.

For `Re z < 1` the power `t^(z-1)` is a Gamma mixture of exponentials,
`t^(z-1) = Γ(1 - z)⁻¹ ∫₀^∞ s^(-z) e^(-ts) ds` (`Complex.integral_Ioi_cpow_neg_smul`). Exchanging
the integrals over `(0, R)` and `(0, ∞)` leaves the damped integrals `∫₀^R e^(-ts) cos t dt` and
`∫₀^R e^(-ts) sin t dt`, which are elementary. Dominated convergence as `R → ∞` leaves the Mellin
transforms `∫₀^∞ s^(a-1) / (1 + s²) ds = π / (2 sin(π a / 2))` at `a = 2 - z` and `a = 1 - z`.

## Main results

* `Complex.tendsto_integral_cpow_mul_cos`: DLMF 5.9.6.
* `Complex.tendsto_integral_cpow_mul_sin`: DLMF 5.9.7.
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

private theorem Gamma_mul_cos_sin_half {z : ℂ} (h₀ : 0 < z.re) (h₁ : z.re < 1) :
    (Gamma (1 - z))⁻¹ * (π / (2 * sin (π * z / 2))) = Gamma z * cos (π * z / 2) ∧
    (π : ℂ) / (2 * Gamma (1 - z) * cos (π * z / 2)) = Gamma z * sin (π * z / 2) := by
  have hΓ := Gamma_ne_zero_of_re_pos (by simp; linarith : 0 < (1 - z).re)
  -- `sin (π z) ≠ 0`, since `Γ(z) Γ(1 - z) = π / sin (π z)` does not vanish
  have h2 : sin (π * z) ≠ 0 := fun h ↦ mul_ne_zero (Gamma_ne_zero_of_re_pos h₀) hΓ (by
    rw [Gamma_mul_Gamma_one_sub, h, div_zero])
  rw [show (π : ℂ) * z = 2 * (π * z / 2) by ring, sin_two_mul] at h2
  have hs : sin (π * z / 2) ≠ 0 := (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 h2).1).2
  have hc : cos (π * z / 2) ≠ 0 := (mul_ne_zero_iff.1 h2).2
  have hrefl := Gamma_mul_Gamma_one_sub z
  rw [show (π : ℂ) * z = 2 * (π * z / 2) by ring, sin_two_mul] at hrefl
  rw [eq_div_of_mul_eq hΓ hrefl]
  generalize sin (π * z / 2) = S at hs ⊢
  generalize cos (π * z / 2) = C at hc ⊢
  constructor <;> field_simp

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
    (fun s R hs ↦ (abs_sub _ _).trans (add_le_add (by
      rw [abs_mul, abs_of_pos hs]; exact mul_le_of_le_one_right hs.le (Real.abs_cos_le_one R))
      (Real.abs_sin_le_one R)))
  rw [hM] at hlim
  rw [← (Gamma_mul_cos_sin_half h₀ h₁).1]
  refine (hlim.const_mul _).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  rw [integral_cpow_mul_eq_integral_laplace_on_interval h₁ hR
    (integrableOn_cpow_mul_Ioc (a := 0) (by linarith)
      Real.measurable_cos (fun t _ ↦ by simpa using Real.abs_cos_le_one t) R)]
  simp_rw [Real.integral_exp_neg_mul_mul_cos]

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
    (fun s R hs ↦ (abs_add_le _ _).trans (add_le_add (by
      rw [abs_mul, abs_of_pos hs]; exact mul_le_of_le_one_right hs.le (Real.abs_sin_le_one R))
      (Real.abs_cos_le_one R)))
  rw [hM] at hlim
  rw [show (π : ℂ) / (2 * Gamma (1 - z) * cos (π * z / 2)) =
    (Gamma (1 - z))⁻¹ * (π / (2 * cos (π * z / 2))) by ring]
  refine (hlim.const_mul _).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  rw [integral_cpow_mul_eq_integral_laplace_on_interval h₁ hR
    (integrableOn_cpow_mul_Ioc (a := 1) (by linarith)
      Real.measurable_sin (fun t ht ↦ by
        simpa [abs_of_pos ht] using Real.abs_sin_le_abs (x := t)) R)]
  simp_rw [Real.integral_exp_neg_mul_mul_sin]

/-- **The generalized Fresnel integrals** (DLMF 5.9.8–5.9.9): for `n ≥ 2`,
`∫₀^R cos(tⁿ) dt → Γ(1 + 1/n) cos(π / (2n))` and `∫₀^R sin(tⁿ) dt → Γ(1 + 1/n) sin(π / (2n))` as
`R → ∞`. -/
theorem tendsto_integral_cos_pow_sin_pow {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, Real.cos (t ^ n)) atTop
        (𝓝 (Real.Gamma (1 + 1 / n) * Real.cos (π / (2 * n)))) ∧
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, Real.sin (t ^ n)) atTop
        (𝓝 (Real.Gamma (1 + 1 / n) * Real.sin (π / (2 * n)))) := by
  have hn0 : 0 < n := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set x : ℝ := 1 / n with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one (by linarith)]; linarith
  have hΓ : Real.Gamma (1 + 1 / n) = (n : ℝ)⁻¹ * Real.Gamma x := by
    rw [add_comm, Real.Gamma_add_one hx0.ne', hx, one_div]
  have harg : π / (2 * n) = π * x / 2 := by rw [hx]; ring
  rw [hΓ, harg]
  constructor
  · have h := tendsto_integral_rpow_mul_of_cpow (x := x) (g := Real.cos)
      (tendsto_integral_cpow_mul_cos (z := x) (by simpa using hx0) (by simpa using hx1))
    have hv : Gamma (x : ℂ) * cos (π * (x : ℂ) / 2) =
        ((Real.Gamma x * Real.cos (π * x / 2) : ℝ) : ℂ) := by
      simp only [ofReal_mul, ofReal_div, ofReal_cos, ofReal_ofNat, Gamma_ofReal]
    rw [hv, ofReal_re] at h
    simpa only [mul_assoc] using TauCeti.intervalIntegral.tendsto_integral_comp_pow hn0 h
  · have h := tendsto_integral_rpow_mul_of_cpow (x := x) (g := Real.sin)
      (tendsto_integral_cpow_mul_sin (z := x) (by simp; linarith) (by simpa using hx1))
    have hv : Gamma (x : ℂ) * sin (π * (x : ℂ) / 2) =
        ((Real.Gamma x * Real.sin (π * x / 2) : ℝ) : ℂ) := by
      simp only [ofReal_mul, ofReal_div, ofReal_sin, ofReal_ofNat, Gamma_ofReal]
    rw [(Gamma_mul_cos_sin_half (z := x) hx0 hx1).2, hv, ofReal_re] at h
    simpa only [mul_assoc] using TauCeti.intervalIntegral.tendsto_integral_comp_pow hn0 h

end Complex
