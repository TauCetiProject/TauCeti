/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.OneAddSq
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Damped
import TauCeti.MeasureTheory.Integral.CpowLaplace

/-!
# Oscillatory integrals for the Gamma function

The cosine and sine integrals of Euler (DLMF 5.9.6–5.9.7): for complex `z`,

* `∫₀^R t^(z-1) cos t dt → Γ(z) cos(π z / 2)` as `R → ∞`, for `0 < Re z < 1`;
* `∫₀^R t^(z-1) sin t dt → π / (2 Γ(1 - z) cos(π z / 2))` as `R → ∞`, for `-1 < Re z < 1`.

The integrals converge only conditionally at infinity, so they are stated as limits of integrals
over `(0, R)`. The sine form is DLMF's `Γ(z) sin(π z / 2)` with the removable singularity at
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

/-- For `Re z < 1` and `R ≥ 0`, exchanging the integrals in the Gamma mixture
`t^(z-1) = Γ(1 - z)⁻¹ ∫₀^∞ s^(-z) e^(-ts) ds` gives
`∫₀^R t^(z-1) g t dt = Γ(1 - z)⁻¹ ∫₀^∞ s^(-z) ∫₀^R e^(-ts) g t dt ds`. -/
private theorem integral_cpow_mul_eq {z : ℂ} (hz : z.re < 1) {R : ℝ} (hR : 0 ≤ R) {g : ℝ → ℝ}
    (hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * g t) (Ioc 0 R)) :
    ∫ t in (0 : ℝ)..R, (t : ℂ) ^ (z - 1) * g t = (Gamma (1 - z))⁻¹ *
      ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (-z) *
        ((∫ t in (0 : ℝ)..R, Real.exp (-(t * s)) * g t : ℝ) : ℂ) := by
  set G : ℝ → ℂ := (Ioc 0 R).indicator fun t ↦ (g t : ℂ)
  have he : -(-z + 1) = z - 1 := by ring
  have hset : Ioi (0 : ℝ) ∩ Ioc 0 R = Ioc 0 R := inter_eq_right.2 Ioc_subset_Ioi_self
  have hG : (fun t : ℝ ↦ (t : ℂ) ^ (-(-z + 1)) • G t) =
      (Ioc 0 R).indicator fun t ↦ (t : ℂ) ^ (z - 1) * g t := by
    funext t
    by_cases ht : t ∈ Ioc 0 R <;> simp [G, he, ht]
  have h := integral_Ioi_cpow_neg_smul (α := -z) (g := G) (by simpa using hz)
    (by rw [hG]; exact ((integrable_indicator_iff measurableSet_Ioc).2 hint).integrableOn)
  rw [hG, setIntegral_indicator measurableSet_Ioc, hset, neg_add_eq_sub,
    smul_eq_mul] at h
  rw [intervalIntegral.integral_of_le hR, h]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  have hI : (fun x : ℝ ↦ Real.exp (-(x * s)) • G x) =
      (Ioc 0 R).indicator fun x ↦ ((Real.exp (-(x * s)) * g x : ℝ) : ℂ) := by
    funext x
    rw [← indicator_smul_apply (Ioc 0 R) (fun x ↦ Real.exp (-(x * s)))]
    simp only [ofReal_mul, real_smul]
  rw [smul_eq_mul, hI, setIntegral_indicator measurableSet_Ioc, hset,
    intervalIntegral.integral_of_le hR, integral_complex_ofReal]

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

/-- Dominated convergence for `∫₀^∞ s^(-z) K_R(s) ds` as `R → ∞`, where
`K_R(s) = (p s - e^(-Rs) q s R) / (1 + s²)` with `|q s R| ≤ s + 1`. If `s^(-z) p s / (1 + s²)` is
not integrable on `(0, ∞)`, then neither is `s^(-z) K_R(s)` for `R ≥ 1`, and both sides are `0`. -/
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

/-- If `|g t| ≤ t ^ a` for `t > 0` and `-1 < Re z - 1 + a`, then `t^(z-1) g t` is integrable on
`(0, R]`. -/
private theorem integrableOn_cpow_mul_Ioc {z : ℂ} {a : ℝ} (ha : -1 < z.re - 1 + a) {g : ℝ → ℝ}
    (hg : Measurable g) (hgb : ∀ t, 0 < t → |g t| ≤ t ^ a) (R : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * g t) (Ioc 0 R) := by
  refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) ha).1.mono'
    (by fun_prop : Measurable fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * g t).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht ↦ ?_))
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1, norm_real, Real.norm_eq_abs, sub_re, one_re,
    Real.rpow_add ht.1]
  exact mul_le_mul_of_nonneg_left (hgb t ht.1) (Real.rpow_nonneg ht.1.le _)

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
  have hval : (Gamma (1 - z))⁻¹ * (π / (2 * sin (π * z / 2))) = Gamma z * cos (π * z / 2) := by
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
    field_simp
  rw [← hval]
  refine (hlim.const_mul _).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  rw [integral_cpow_mul_eq h₁ hR (integrableOn_cpow_mul_Ioc (a := 0) (by linarith)
    Real.measurable_cos (fun t _ ↦ by simpa using Real.abs_cos_le_one t) R)]
  simp_rw [TauCeti.integral_exp_neg_mul_mul_cos]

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
  rw [integral_cpow_mul_eq h₁ hR (integrableOn_cpow_mul_Ioc (a := 1) (by linarith)
    Real.measurable_sin (fun t ht ↦ by
      simpa [abs_of_pos ht] using Real.abs_sin_le_abs (x := t)) R)]
  simp_rw [TauCeti.integral_exp_neg_mul_mul_sin]

/-- A limit of the complex integrals `∫₀^R t^(x-1) g t dt` at a real exponent `x` gives the limit
of the real integrals, with the real part of the limit. -/
private theorem tendsto_integral_rpow_mul_of_cpow {x : ℝ} {g : ℝ → ℝ} {L : ℂ}
    (h : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, (t : ℂ) ^ ((x : ℂ) - 1) * g t) atTop (𝓝 L)) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, t ^ (x - 1) * g t) atTop (𝓝 L.re) := by
  refine ((continuous_re.tendsto L).comp h).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  have hc : ∫ t in (0 : ℝ)..R, (t : ℂ) ^ ((x : ℂ) - 1) * g t =
      ∫ t in (0 : ℝ)..R, ((t ^ (x - 1) * g t : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hR] at ht
    simp only [ofReal_mul, ofReal_cpow ht.1, ofReal_sub, ofReal_one]
  rw [Function.comp_apply, hc, intervalIntegral.integral_ofReal, ofReal_re]

/-- The substitution `u = tⁿ`: for `n > 0` and `R ≥ 0`,
`∫₀^(Rⁿ) u^(1/n - 1) g u du = n ∫₀^R g(tⁿ) dt`. -/
private theorem integral_rpow_mul_eq_integral_comp_pow {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 ≤ R)
    (g : ℝ → ℝ) :
    ∫ u in (0 : ℝ)..R ^ n, u ^ ((1 : ℝ) / n - 1) * g u = n * ∫ t in (0 : ℝ)..R, g (t ^ n) := by
  have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (a := 0) (b := R)
    (f := fun t ↦ t ^ n) (f' := fun t ↦ n * t ^ (n - 1))
    (g := fun u ↦ u ^ ((1 : ℝ) / n - 1) * g u) (by fun_prop)
    (fun t _ ↦ by simpa using hasDerivAt_pow n t)
    (fun t ht ↦ by have : 0 < t := by simpa [hR] using ht.1
                   positivity)
  rw [zero_pow hn.ne'] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (.of_forall fun t ht ↦ ?_)
  rw [uIoc_of_le hR] at ht
  have h1 : (t ^ n) ^ ((1 : ℝ) / n - 1) * t ^ (n - 1) = 1 := by
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [← Real.rpow_natCast t n, ← Real.rpow_mul ht.1.le, ← Real.rpow_natCast t (n - 1),
      ← Real.rpow_add ht.1, Nat.cast_sub hn, Nat.cast_one,
      show (n : ℝ) * (1 / n - 1) + (n - 1) = 0 by field_simp; ring, Real.rpow_zero]
  simp only [smul_eq_mul, Function.comp_apply]
  linear_combination (n * g (t ^ n)) * h1

/-- If `∫₀^R t^(1/n - 1) g t dt → L`, then `∫₀^R g(tⁿ) dt → L / n`. -/
private theorem tendsto_integral_comp_pow {n : ℕ} (hn : 0 < n) {g : ℝ → ℝ} {L : ℝ}
    (hg : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, t ^ ((1 : ℝ) / n - 1) * g t) atTop (𝓝 L)) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, g (t ^ n)) atTop (𝓝 ((n : ℝ)⁻¹ * L)) := by
  refine ((hg.comp (tendsto_pow_atTop hn.ne')).const_mul (n : ℝ)⁻¹).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  rw [Function.comp_apply, integral_rpow_mul_eq_integral_comp_pow hn hR,
    inv_mul_cancel_left₀ (by positivity)]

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
    simpa only [mul_assoc] using tendsto_integral_comp_pow hn0 h
  · have h := tendsto_integral_rpow_mul_of_cpow (x := x) (g := Real.sin)
      (tendsto_integral_cpow_mul_sin (z := x) (by simp; linarith) (by simpa using hx1))
    have hv : (π : ℂ) / (2 * Gamma (1 - (x : ℂ)) * cos (π * (x : ℂ) / 2)) =
        ((π / (2 * Real.Gamma (1 - x) * Real.cos (π * x / 2)) : ℝ) : ℂ) := by
      rw [show (1 : ℂ) - x = ((1 - x : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal]
      simp only [ofReal_mul, ofReal_div, ofReal_cos, ofReal_ofNat]
    rw [hv, ofReal_re] at h
    convert tendsto_integral_comp_pow hn0 h using 2
    rw [mul_assoc]
    congr 1
    -- `π / (2 Γ(1 - x) cos(π x / 2)) = Γ(x) sin(π x / 2)` by the reflection formula
    have hs : 0 < Real.sin (π * x / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hc : 0 < Real.cos (π * x / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hG := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - x)
    have hrefl := Real.Gamma_mul_Gamma_one_sub x
    rw [show π * x = 2 * (π * x / 2) by ring, Real.sin_two_mul] at hrefl
    rw [eq_div_of_mul_eq hG.ne' hrefl]
    field_simp

end Complex
