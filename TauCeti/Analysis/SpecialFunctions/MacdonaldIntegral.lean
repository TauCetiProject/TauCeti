/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.Beta
import TauCeti.Analysis.MellinTransform.Convolution.Basic
import TauCeti.Analysis.MellinTransform.Uniqueness
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Macdonald integral and its Mellin transform

For `c > 0` and every complex `a`, the integral

`Q_a(c) = ∫₀^∞ s^{a - 1} e^{-s - c/s} ds`

converges absolutely, since `e^{-c/s}` vanishes to infinite order at `s = 0`. Classically
`Q_a(c) = 2 c^{a/2} K_a(2 √c)` with the modified Bessel function `K_a` of the second kind
(Macdonald's function; DLMF 10.32.10). This file works with the integral itself; `K_a` on the
positive axis is `Complex.positiveAxisBesselK`, built on this file in
`TauCeti/Analysis/SpecialFunctions/Bessel/PositiveAxisK.lean`. As the multiplicative
convolution of `s ↦ s^a e^{-s}` with `s ↦ e^{-s}`, its Mellin transform in `c` is a product of
two Gamma functions (the integral form of DLMF 10.43.19):

`∫₀^∞ c^{t - 1} Q_a(c) dc = Γ(t) Γ(t + a)`   for `Re t > 0`, `Re (t + a) > 0`.

The product `Γ(t) Γ(t + a)` is integrable on every vertical line avoiding the poles of both
factors (`Complex.verticalIntegrable_Gamma_mul_Gamma_add`), and `Q_a` is continuous, so Mellin
inversion recovers `Q_a` as the Mellin–Barnes integral

`Q_a(c) = (1 / 2π) ∫ c^{-(σ + i y)} Γ(σ + i y) Γ(σ + a + i y) dy`   for `σ > 0`, `σ + Re a > 0`.

This is the starting point of the residue expansion of `Q_a(c)`, obtained by shifting the line
to the left across the poles of `Γ(t) Γ(t + a)` at `t = -k` and `t = -a - k`. For `a` not an
integer these poles are simple and the expansion is in the powers `c^k` and `c^{a + k}`; for
integer `a` the two families overlap in double poles, which contribute terms `c^m log c`. That
expansion is not proved here.

The substitution `s = (ζ / 2) e^u` turns Schläfli's integral for `K_p` (DLMF 10.32.9) into the
Macdonald integral: for real `ζ > 0` and complex `p`,

`∫₀^∞ e^{-ζ cosh u} cosh (p u) du = ½ (ζ / 2)^{-p} Q_p(ζ² / 4)`.

The left side converges absolutely for `Re ζ > 0` and is holomorphic in `ζ` there, so identities
proved on the positive axis extend to the right half-plane by the identity theorem. By
DLMF 9.13.4 and 10.32.9, for `n ≥ 1` and `z ≠ 0` with `|arg z| < p π`, the generalized Airy
function `A_n` of Swanson and Headley is `(2p / π) sin (p π) z^{1/2}` times Schläfli's integral
at `p = 1 / (n + 2)` and `ζ = 2p z^{(n + 2)/2}`. That representation is not proved here.

For `Re a > -1/2` the Macdonald integral also has a Laplace form, the integral form of
DLMF 10.32.8: for real `ζ > 0`,

`Q_a(ζ²/4) = (2 √π / Γ(a + 1/2)) (ζ²/4)^a ∫₁^∞ e^{-ζ r} (r² - 1)^{a - 1/2} dr`.

Both sides are continuous in `c = ζ²/4`, so it suffices to compare Mellin transforms. Writing
`(r² - 1)^{a - 1/2}` on `(1, ∞)` as the Beta weight `y^{1/2 - a} (1 - y)^{a - 1/2}` at `y = r^{-2}`,
the Mellin transform of the right side is a Beta function times a Gamma function at `2(t + a)`,
and the duplication formula turns it into `Γ(t) Γ(t + a)`. The substitution `r = 1 + t/ζ` gives
the form

`Q_a(ζ²/4) = (2^{1 - 2a} √π / Γ(a + 1/2)) ζ^{a - 1/2} e^{-ζ} ∫₀^∞ e^{-t} (t (2 + t/ζ))^{a - 1/2} dt`

which is the shape of the Laplace integral for Airy's function (DLMF 9.5.8).

The Laplace integral on the right is holomorphic in `ζ` on the slit plane: there
`|arg (t/ζ)| = |arg ζ|`, which keeps `2 + t/ζ` away from zero locally uniformly in `ζ`.

## Main results

* `Complex.integrableOn_cpow_mul_exp_neg_add_div_Ioi` and
  `Complex.continuousOn_integral_cpow_mul_exp_neg_add_div_Ioi`: `Q_a(c)` converges for `c > 0`
  and is continuous there.
* `Complex.tendsto_integral_cpow_mul_exp_neg_add_div_Ioi`: for `Re a > 0`, `Q_a(c) → Γ(a)` as
  `c → 0⁺`.
* `Complex.hasMellin_integral_cpow_mul_exp_neg_add_div_Ioi`: the Mellin transform of `Q_a` is
  `Γ(t) Γ(t + a)`.
* `Complex.mellinInv_Gamma_mul_Gamma_add`: the Mellin–Barnes integral of `Q_a`.
* `Complex.integral_exp_neg_mul_cosh_mul_cosh_Ioi`: Schläfli's integral as a Macdonald integral.
* `Complex.mellinConvergent_exp_neg_mul_add_inv` and `Complex.mellin_exp_neg_mul_add_inv`: the
  Mellin transform of `x ↦ e^{-(ζ / 2)(x + x⁻¹)}` converges everywhere for `ζ > 0`, and is
  `∫_ℝ e^{-p u} e^{-ζ cosh u} du` in logarithmic coordinates.
* `Complex.integrable_exp_mul_mul_exp_neg_mul_cosh` and
  `Real.integrable_exp_mul_mul_exp_neg_mul_cosh`: `e^{p u} e^{-ζ cosh u}` is integrable on the
  line for `Re ζ > 0`, and `Complex.integral_exp_mul_mul_exp_neg_mul_cosh` folds its integral
  onto the half-line as `2 ∫₀^∞ e^{-ζ cosh u} cosh (p u) du`.
* `Complex.integrable_exp_neg_mul_cosh_mul_cosh` and
  `Complex.differentiableOn_integral_exp_neg_mul_cosh_mul_cosh_Ioi`: Schläfli's integrand is
  integrable on the line, and Schläfli's integral is holomorphic in `ζ` on the right half-plane.
  `Real.integrable_cosh_mul_mul_exp_neg_mul_cosh` is the integrability of the real integrand.
* `Complex.integral_cpow_mul_exp_neg_add_div_Ioi_eq_integral_Ioi_one` and
  `Complex.integral_cpow_mul_exp_neg_add_div_Ioi_eq_integral_two_add`: the Laplace form of `Q_a`
  over `(1, ∞)`, and after the substitution `r = 1 + t/ζ`.
* `Complex.integral_two_add_div_cpow`: the factor `2` of the kernel `(2 + t/z)^α` comes out of
  the Laplace integral as `2^α`, leaving the kernel `(1 + t/(2z))^α`.
* `Complex.analyticOnNhd_integral_exp_neg_mul_cpow_mul_two_add_div_cpow_Ioi`: the Laplace integral
  `ζ ↦ ∫₀^∞ e^{-t} t^{a - 1/2} (2 + t/ζ)^{a - 1/2} dt` is holomorphic on the slit plane.

## References

* NIST Digital Library of Mathematical Functions, equations 9.5.8, 9.13.4, 10.32.8, 10.32.9,
  10.32.10 and 10.43.19.
* G. N. Watson, *A Treatise on the Theory of Bessel Functions*, 2nd ed., §6.22.

The Mellin-inversion proof of `Complex.mellinInv_Gamma_mul_Gamma_add` follows that of
`Complex.mellinInv_Gamma_mul_Gamma_sub` in
`TauCeti/Analysis/SpecialFunctions/Gamma/MellinBarnes/Basic.lean`, and the holomorphy proof of
`Complex.differentiableOn_integral_exp_neg_mul_cosh_mul_cosh_Ioi` follows that of
`Complex.differentiableOn_integral_cpow_mul_exp_neg_mul_Ioi` in
`TauCeti/Analysis/SpecialFunctions/Gamma/IntegralComplexRate.lean`.
-/

public section

open Real Set MeasureTheory Filter Topology
open Complex hiding exp continuous_exp

namespace Complex

/-- For `c > 0` and every complex `a`, the Macdonald integrand `s^{a - 1} e^{-s - c/s}` is
integrable on `(0, ∞)`. -/
theorem integrableOn_cpow_mul_exp_neg_add_div_Ioi (a : ℂ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ (a - 1) * Real.exp (-(s + c / s))) (Ioi 0) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 < a.re + n :=
    ⟨⌈-a.re⌉₊ + 1, by push_cast; linarith [Nat.le_ceil (-a.re)]⟩
  refine ((Real.GammaIntegral_convergent hn).const_mul (n.factorial / c ^ n)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  have hexp : Real.exp (-(c / s)) ≤ n.factorial / c ^ n * s ^ n :=
    (TauCeti.exp_neg_le_factorial_div_pow (div_pos hc hs) n).trans_eq (by rw [div_pow]; field_simp)
  calc ‖(s : ℂ) ^ (a - 1) * Real.exp (-(s + c / s))‖
      = s ^ (a.re - 1) * (Real.exp (-s) * Real.exp (-(c / s))) := by
        simp [norm_cpow_eq_rpow_re_of_pos hs, norm_exp, Real.exp_add, mul_comm]
    _ ≤ s ^ (a.re - 1) * (Real.exp (-s) * (n.factorial / c ^ n * s ^ n)) := by gcongr
    _ = _ := by
        rw [add_sub_right_comm, Real.rpow_add hs, Real.rpow_natCast]
        ring

/-- The Macdonald integral `c ↦ ∫₀^∞ s^{a - 1} e^{-s - c/s} ds` is continuous on `(0, ∞)`. -/
theorem continuousOn_integral_cpow_mul_exp_neg_add_div_Ioi (a : ℂ) :
    ContinuousOn (fun c : ℝ ↦ ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (a - 1) * Real.exp (-(s + c / s)))
      (Ioi 0) := by
  intro c₀ (hc₀ : 0 < c₀)
  -- for `c > c₀ / 2` the integrand is dominated by the integrand at `c₀ / 2`
  have hnhds : Ioi (c₀ / 2) ∈ 𝓝 c₀ := Ioi_mem_nhds (half_lt_self hc₀)
  refine (continuousAt_of_dominated (bound := fun s : ℝ ↦
    ‖(s : ℂ) ^ (a - 1) * Real.exp (-(s + c₀ / 2 / s))‖) ?_ ?_
    (integrableOn_cpow_mul_exp_neg_add_div_Ioi a (half_pos hc₀)).norm ?_).continuousWithinAt
  · filter_upwards [hnhds] with c (hc : c₀ / 2 < c)
    exact (integrableOn_cpow_mul_exp_neg_add_div_Ioi a
      ((half_pos hc₀).trans hc)).aestronglyMeasurable
  · filter_upwards [hnhds] with c (hc : c₀ / 2 < c)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg (exp_pos _).le,
      Real.norm_of_nonneg (exp_pos _).le]
    gcongr
  · exact Eventually.of_forall fun s ↦ by fun_prop

/-- **The Macdonald integral at `c = 0`.** For `Re a > 0`, `∫₀^∞ s^{a - 1} e^{-s - c/s} ds` tends
to Euler's integral `Γ(a)` as `c → 0` through `c ≥ 0`. -/
theorem tendsto_integral_cpow_mul_exp_neg_add_div_Ioi {a : ℂ} (ha : 0 < a.re) :
    Tendsto (fun c : ℝ ↦ ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (a - 1) * Real.exp (-(s + c / s)))
      (𝓝[≥] 0) (𝓝 (Gamma a)) := by
  rw [Gamma_eq_integral ha, GammaIntegral]
  -- for `c ≥ 0` the integrand is dominated by Euler's integrand `|s^{a - 1}| e^{-s}`
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s : ℝ ↦ ‖(s : ℂ) ^ (a - 1)‖ * Real.exp (-s)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun c ↦ Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [self_mem_nhdsWithin] with c (hc : 0 ≤ c)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [norm_mul, norm_real, Real.norm_of_nonneg (exp_pos _).le]
    gcongr
    linarith [div_nonneg hc hs.le]
  · refine IntegrableOn.congr_fun (GammaIntegral_convergent ha).norm (fun s _ ↦ ?_)
      measurableSet_Ioi
    rw [norm_mul, norm_real, Real.norm_of_nonneg (exp_pos _).le, mul_comm]
  · refine Eventually.of_forall fun s ↦ tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hcont : Continuous fun c : ℝ ↦ (s : ℂ) ^ (a - 1) * Real.exp (-(s + c / s)) := by
      fun_prop
    simpa [mul_comm] using hcont.tendsto 0

/-- **The Mellin transform of the Macdonald integral** (the integral form of DLMF 10.43.19). For
`Re t > 0` and `Re (t + a) > 0`, the Mellin transform of `c ↦ ∫₀^∞ s^{a - 1} e^{-s - c/s} ds`
converges at `t` and equals `Γ(t) Γ(t + a)`. -/
theorem hasMellin_integral_cpow_mul_exp_neg_add_div_Ioi {a t : ℂ} (ht : 0 < t.re)
    (hta : 0 < (t + a).re) :
    HasMellin (fun c : ℝ ↦ ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (a - 1) * Real.exp (-(s + c / s))) t
      (Gamma t * Gamma (t + a)) := by
  -- the Macdonald integral is the multiplicative convolution of `s^a e^{-s}` with `e^{-s}`
  have hf : MellinConvergent (fun s : ℝ ↦ (s : ℂ) ^ a • (Real.exp (-s) : ℂ)) t :=
    MellinConvergent.cpow_smul.mpr <|
      (GammaIntegral_convergent hta).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi
  have h := TauCeti.hasMellin_mellinConv hf (TauCeti.hasMellin_exp_neg ht).1
  rw [mellin_cpow_smul, (TauCeti.hasMellin_exp_neg hta).2, (TauCeti.hasMellin_exp_neg ht).2,
    mul_comm] at h
  refine (TauCeti.hasMellin_congr fun c _ ↦ (TauCeti.mellinConv_def _ _ c).trans <|
    setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_).mp h
  rw [smul_eq_mul, cpow_sub _ _ (ofReal_ne_zero.mpr hs.ne'), cpow_one, neg_add, Real.exp_add]
  push_cast
  ring

/-- **The Mellin–Barnes integral of the Macdonald integral.** On every vertical line
`Re t = σ` with `σ > 0` and `σ + Re a > 0`, Mellin inversion of `Γ(t) Γ(t + a)` gives
`∫₀^∞ s^{a - 1} e^{-s - c/s} ds` for `c > 0`. -/
theorem mellinInv_Gamma_mul_Gamma_add {a : ℂ} {σ : ℝ} (hσ : 0 < σ) (hσa : 0 < σ + a.re) {c : ℝ}
    (hc : 0 < c) :
    mellinInv σ (fun t ↦ Gamma t * Gamma (t + a)) c =
      ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (a - 1) * Real.exp (-(s + c / s)) := by
  set f : ℝ → ℂ := fun c ↦ ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (a - 1) * Real.exp (-(s + c / s))
  have hline (y : ℝ) : Gamma (σ + y * I) * Gamma (σ + y * I + a) = mellin f (σ + y * I) :=
    ((hasMellin_integral_cpow_mul_exp_neg_add_div_Ioi (by simpa using hσ)
      (by simpa using hσa)).2).symm
  have hint : VerticalIntegrable (mellin f) σ :=
    (verticalIntegrable_Gamma_mul_Gamma_add (fun n h ↦ by linarith [n.cast_nonneg' (α := ℝ)])
      (fun n h ↦ by linarith [n.cast_nonneg' (α := ℝ)])).congr (Eventually.of_forall hline)
  have hconv : MellinConvergent f σ :=
    (hasMellin_integral_cpow_mul_exp_neg_add_div_Ioi (t := σ) (a := a) (by simpa using hσ)
      (by simpa using hσa)).1
  rw [mellinInv]
  simp_rw [hline]
  rw [← mellinInv, mellinInv_mellin_eq σ f hc hconv hint
    ((continuousOn_integral_cpow_mul_exp_neg_add_div_Ioi a).continuousAt (Ioi_mem_nhds hc))]

/-- For `ζ > 0` and `s > 0`, `s + (ζ² / 4) / s = (ζ / 2) (x + x⁻¹)` at `x = (2 / ζ) s`. -/
private lemma integrand_eq_comp_mul_left {ζ : ℝ} (hζ : 0 < ζ) (p : ℂ) :
    EqOn (fun s : ℝ ↦ (s : ℂ) ^ (p - 1) * Real.exp (-(s + ζ ^ 2 / 4 / s)))
      (fun s : ℝ ↦ (s : ℂ) ^ (p - 1) •
        ((Real.exp (-(ζ / 2 * (2 / ζ * s + (2 / ζ * s)⁻¹))) : ℝ) : ℂ)) (Ioi 0) := by
  intro s (hs : 0 < s)
  simp only [smul_eq_mul]
  congr 4
  field_simp
  ring

/-- The Mellin transform of `x ↦ e^{-(ζ / 2)(x + x⁻¹)}` converges at every `p` for `ζ > 0`. -/
theorem mellinConvergent_exp_neg_mul_add_inv {ζ : ℝ} (hζ : 0 < ζ) (p : ℂ) :
    MellinConvergent (fun x : ℝ ↦ ((Real.exp (-(ζ / 2 * (x + x⁻¹))) : ℝ) : ℂ)) p :=
  (MellinConvergent.comp_mul_left (div_pos two_pos hζ)).mp
    ((integrableOn_cpow_mul_exp_neg_add_div_Ioi p (c := ζ ^ 2 / 4) (by positivity)).congr_fun
      (integrand_eq_comp_mul_left hζ p) measurableSet_Ioi)

/-- In logarithmic coordinates `x = e^{-u}`, `(ζ / 2) (x + x⁻¹) = ζ cosh u`. -/
private lemma exp_neg_mul_add_inv_exp_neg (ζ u : ℝ) :
    ((Real.exp (-(ζ / 2 * (Real.exp (-u) + (Real.exp (-u))⁻¹))) : ℝ) : ℂ) =
      cexp (-((ζ : ℂ) * Real.cosh u)) := by
  rw [Real.cosh_eq, ← Real.exp_neg, neg_neg, ofReal_exp]
  push_cast
  ring_nf

/-- In logarithmic coordinates, the Mellin transform of `x ↦ e^{-(ζ / 2)(x + x⁻¹)}` at `p` is
`∫_ℝ e^{-p u} e^{-ζ cosh u} du`, for every real `ζ` and complex `p`. -/
theorem mellin_exp_neg_mul_add_inv (ζ : ℝ) (p : ℂ) :
    mellin (fun x : ℝ ↦ ((Real.exp (-(ζ / 2 * (x + x⁻¹))) : ℝ) : ℂ)) p =
      ∫ u : ℝ, cexp (-p * u) * cexp (-((ζ : ℂ) * Real.cosh u)) := by
  simp only [TauCeti.mellin_eq_integral_exp_smul, exp_neg_mul_add_inv_exp_neg, smul_eq_mul]

/-- The real-`ζ` case of `integrable_exp_mul_mul_exp_neg_mul_cosh`, from the convergence of the
Mellin transform of `x ↦ e^{-(ζ / 2)(x + x⁻¹)}` in logarithmic coordinates. -/
private lemma integrable_exp_mul_mul_exp_neg_mul_cosh_of_real {ζ : ℝ} (hζ : 0 < ζ) (p : ℂ) :
    Integrable (fun u : ℝ ↦ cexp (p * u) * cexp (-((ζ : ℂ) * Real.cosh u))) := by
  have h := (TauCeti.mellinConvergent_iff_integrable_exp_smul _ (-p)).mp
    (mellinConvergent_exp_neg_mul_add_inv hζ (-p))
  simpa only [neg_neg, exp_neg_mul_add_inv_exp_neg, smul_eq_mul] using h

/-- For `Re ζ > 0` and every complex `p`, `u ↦ e^{p u} e^{-ζ cosh u}` is integrable on the real
line. -/
theorem integrable_exp_mul_mul_exp_neg_mul_cosh {ζ : ℂ} (hζ : 0 < ζ.re) (p : ℂ) :
    Integrable (fun u : ℝ ↦ cexp (p * u) * cexp (-(ζ * Real.cosh u))) := by
  refine (integrable_exp_mul_mul_exp_neg_mul_cosh_of_real hζ p).norm.mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun u ↦ le_of_eq ?_)
  simp only [norm_mul, norm_exp_neg_mul_ofReal, ofReal_re]

/-- For `ζ > 0` and every real `σ`, `u ↦ e^{σ u} e^{-ζ cosh u}` is integrable on the real line. -/
theorem _root_.Real.integrable_exp_mul_mul_exp_neg_mul_cosh (σ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    Integrable (fun u : ℝ ↦ Real.exp (σ * u) * Real.exp (-(ζ * Real.cosh u))) := by
  refine (Complex.integrable_exp_mul_mul_exp_neg_mul_cosh (ζ := ζ) (by simpa using hζ) σ).norm.congr
    (Eventually.of_forall fun u ↦ ?_)
  simp [Complex.norm_exp]

/-- For `Re ζ > 0` and every complex `p`, the integral of `e^{p u} e^{-ζ cosh u}` over the real
line is `2 ∫₀^∞ e^{-ζ cosh u} cosh (p u) du`: pair `u` with `-u`. -/
theorem integral_exp_mul_mul_exp_neg_mul_cosh {ζ : ℂ} (hζ : 0 < ζ.re) (p : ℂ) :
    ∫ u : ℝ, cexp (p * u) * cexp (-(ζ * Real.cosh u)) =
      2 * ∫ u in Ioi (0 : ℝ), cexp (-(ζ * Real.cosh u)) * Complex.cosh (p * u) := by
  have hF := integrable_exp_mul_mul_exp_neg_mul_cosh hζ p
  rw [← intervalIntegral.integral_Iic_add_Ioi hF.integrableOn hF.integrableOn,
    ← neg_zero, ← integral_comp_neg_Ioi, neg_zero,
    ← integral_add hF.comp_neg.integrableOn hF.integrableOn, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  simp only [ofReal_neg, Real.cosh_neg, mul_neg]
  rw [mul_left_comm, two_cosh]
  ring

/-- **Schläfli's integral as a Macdonald integral.** For `ζ > 0` and every complex `p`, the
substitution `s = (ζ / 2) e^u` gives
`∫₀^∞ e^{-ζ cosh u} cosh (p u) du = ½ (ζ / 2)^{-p} ∫₀^∞ s^{p - 1} e^{-s - (ζ² / 4) / s} ds`.
Both sides are classically `K_p(ζ)` (DLMF 10.32.9–10.32.10). -/
theorem integral_exp_neg_mul_cosh_mul_cosh_Ioi {ζ : ℝ} (hζ : 0 < ζ) (p : ℂ) :
    ∫ u in Ioi (0 : ℝ), cexp (-((ζ : ℂ) * Real.cosh u)) * Complex.cosh (p * u) =
      (ζ / 2 : ℂ) ^ (-p) / 2 *
        ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (p - 1) * Real.exp (-(s + ζ ^ 2 / 4 / s)) := by
  have hk : 0 < 2 / ζ := div_pos two_pos hζ
  -- folding the Mellin transform of `x ↦ e^{-(ζ / 2)(x + x⁻¹)}` onto the half-line gives
  -- `2 ∫₀^∞ e^{-ζ cosh u} cosh (p u) du`
  have hsplit : mellin (fun x : ℝ ↦ ((Real.exp (-(ζ / 2 * (x + x⁻¹))) : ℝ) : ℂ)) p =
      2 * ∫ u in Ioi (0 : ℝ), cexp (-((ζ : ℂ) * Real.cosh u)) * Complex.cosh (p * u) := by
    rw [mellin_exp_neg_mul_add_inv,
      integral_exp_mul_mul_exp_neg_mul_cosh (by simpa using hζ) (-p)]
    simp only [neg_mul, Complex.cosh_neg]
  -- the two scale factors cancel; the first factor is a nonnegative real, so that
  -- `ofReal_mul_cpow` merges the two powers
  have hcancel : (ζ / 2 : ℂ) * (2 / ζ) = 1 := by
    field_simp [ofReal_ne_zero.mpr hζ.ne']
  have hunit : (ζ / 2 : ℂ) ^ (-p) * ((2 / ζ : ℝ) : ℂ) ^ (-p) = 1 := by
    have h := ofReal_mul_cpow (half_pos hζ).le ((2 / ζ : ℝ) : ℂ) (-p)
    push_cast at h ⊢
    rw [← h, hcancel, one_cpow]
  rw [setIntegral_congr_fun measurableSet_Ioi (integrand_eq_comp_mul_left hζ p), ← mellin,
    mellin_comp_mul_left (fun x : ℝ ↦ ((Real.exp (-(ζ / 2 * (x + x⁻¹))) : ℝ) : ℂ)) p hk,
    hsplit, smul_eq_mul]
  linear_combination
    -(∫ u in Ioi (0 : ℝ), cexp (-((ζ : ℂ) * Real.cosh u)) * Complex.cosh (p * u)) * hunit

/-- For `Re ζ > 0` and every complex `p`, Schläfli's integrand `e^{-ζ cosh u} cosh (p u)` is
integrable on the real line. -/
theorem integrable_exp_neg_mul_cosh_mul_cosh {ζ : ℂ} (hζ : 0 < ζ.re) (p : ℂ) :
    Integrable (fun u : ℝ ↦ cexp (-(ζ * Real.cosh u)) * Complex.cosh (p * u)) := by
  refine (((integrable_exp_mul_mul_exp_neg_mul_cosh hζ p).norm.add
    (integrable_exp_mul_mul_exp_neg_mul_cosh hζ (-p)).norm).div_const 2).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun u ↦ ?_)
  rw [Pi.add_apply, mul_comm, neg_mul]
  exact norm_cosh_mul_le _ _

/-- For `ζ > 0` and every real `ρ`, the real Schläfli integrand `u ↦ cosh(ρ u) e^{-ζ cosh u}` is
integrable on the real line. -/
theorem _root_.Real.integrable_cosh_mul_mul_exp_neg_mul_cosh (ρ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    Integrable (fun u : ℝ ↦ Real.cosh (ρ * u) * Real.exp (-(ζ * Real.cosh u))) := by
  refine (integrable_exp_neg_mul_cosh_mul_cosh (ζ := ζ) (by simpa using hζ) ρ).norm.congr
    (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [norm_mul, norm_exp_neg_mul_ofReal, ofReal_re, ← ofReal_mul, ← ofReal_cosh, norm_real,
    Real.norm_of_nonneg (Real.cosh_pos _).le, mul_comm]

/-- **Schläfli's integral is holomorphic** in `ζ` on the right half-plane: for every complex `p`,
`ζ ↦ ∫₀^∞ e^{-ζ cosh u} cosh (p u) du` is complex differentiable on `Re ζ > 0`. -/
theorem differentiableOn_integral_exp_neg_mul_cosh_mul_cosh_Ioi (p : ℂ) :
    DifferentiableOn ℂ
      (fun ζ : ℂ ↦ ∫ u in Ioi (0 : ℝ), cexp (-(ζ * Real.cosh u)) * Complex.cosh (p * u))
      {ζ | 0 < ζ.re} := by
  intro ζ₀ (hζ₀ : 0 < ζ₀.re)
  -- on the ball of radius `δ = Re ζ₀ / 2` about `ζ₀` we have `Re ζ > δ`
  set δ := ζ₀.re / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hball : Metric.ball ζ₀ δ ∈ 𝓝 ζ₀ := Metric.ball_mem_nhds _ hδ0
  have hre (ζ : ℂ) (hζ : ζ ∈ Metric.ball ζ₀ δ) : δ < ζ.re := by
    rw [Metric.mem_ball, dist_eq_norm] at hζ
    have h := (abs_lt.mp ((abs_re_le_norm (ζ - ζ₀)).trans_lt hζ)).1
    rw [sub_re] at h
    linarith
  set w : ℝ → ℂ := fun u ↦ cexp (-(((δ / 2 : ℝ) : ℂ) * Real.cosh u)) with hw
  have hwδ : (0 : ℝ) < ((δ / 2 : ℝ) : ℂ).re := by simpa using half_pos hδ0
  set bound : ℝ → ℝ := fun u ↦ 2 / δ * (‖cexp (p * u) * w u‖ + ‖cexp (-p * u) * w u‖)
  have hbound : Integrable bound (volume.restrict (Ioi 0)) :=
    (((integrable_exp_mul_mul_exp_neg_mul_cosh hwδ p).norm.add
      (integrable_exp_mul_mul_exp_neg_mul_cosh hwδ (-p)).norm).const_mul (2 / δ)).integrableOn
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi 0))
    (F := fun ζ (u : ℝ) ↦ cexp (-(ζ * Real.cosh u)) * Complex.cosh (p * u))
    (F' := fun ζ (u : ℝ) ↦ cexp (-(ζ * Real.cosh u)) * Complex.cosh (p * u) * -(Real.cosh u))
    hball (Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop))
    (integrable_exp_neg_mul_cosh_mul_cosh hζ₀ p).integrableOn
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_ hbound ?_
  · exact h.2.differentiableAt.differentiableWithinAt
  · refine Eventually.of_forall fun u ζ hζ ↦ ?_
    have hc : 0 < Real.cosh u := Real.cosh_pos u
    calc ‖cexp (-(ζ * Real.cosh u)) * Complex.cosh (p * u) * -(Real.cosh u : ℂ)‖
        = ‖Complex.cosh (p * u)‖ * (Real.exp (-(ζ.re * Real.cosh u)) * Real.cosh u) := by
          rw [norm_mul, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hc.le,
            norm_exp_neg_mul_ofReal]
          ring
      _ ≤ ‖Complex.cosh (p * u)‖ * (2 / δ * Real.exp (-(δ / 2 * Real.cosh u))) :=
          mul_le_mul_of_nonneg_left (TauCeti.exp_neg_mul_mul_le hδ0 (hre ζ hζ).le _)
            (norm_nonneg _)
      _ = 2 / δ * (‖Complex.cosh (p * u)‖ * ‖w u‖) := by
          simp only [hw, norm_exp_neg_mul_ofReal, ofReal_re]
          ring
      _ ≤ bound u := by
          simp only [bound, ← norm_mul, neg_mul]
          gcongr
          linarith [norm_cosh_mul_le (p * u) (w u), norm_nonneg (cexp (p * u) * w u),
            norm_nonneg (cexp (-(p * u)) * w u)]
  · refine Eventually.of_forall fun u ζ _ ↦ ?_
    exact (((hasDerivAt_id' ζ).mul_const (Real.cosh u : ℂ)).neg.cexp.mul_const
      (Complex.cosh (p * u))).congr_deriv (by simp only [Pi.neg_apply]; ring)

/-! ### The Laplace form -/

/-- `2^{1 - w} = 2 · 2^{-w}`. -/
private theorem two_cpow_one_sub (w : ℂ) : (2 : ℂ) ^ (1 - w) = 2 * 2 ^ (-w) := by
  rw [sub_eq_add_neg, cpow_add _ _ two_ne_zero, cpow_one]

/-- `√π ≠ 0` in `ℂ`. -/
private theorem ofReal_sqrt_pi_ne_zero : (√π : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'

/-- The Poisson weight `r ↦ (r² - 1)^{a - 1/2}` on `(1, ∞)`, extended by zero, written as the
Beta weight `y^{1/2 - a} (1 - y)^{a - 1/2}` on `(0, 1]` at `y = r^{-2}`. -/
private noncomputable def poissonWeight (a : ℂ) (r : ℝ) : ℂ :=
  (Ioc 0 1).indicator (fun y : ℝ ↦ (y : ℂ) ^ (-(a - 1 / 2)) * (1 - (y : ℂ)) ^ (a - 1 / 2))
    (r ^ (-2 : ℝ))

private theorem measurable_poissonWeight (a : ℂ) : Measurable (poissonWeight a) :=
  (Measurable.indicator (by fun_prop) measurableSet_Ioc).comp (by fun_prop)

/-- For `Re a > -1/2` and `Re (s/(-2) - (a - 1/2)) > 0`, the Mellin transform of the Poisson weight
at `s` is `(1/2) B(s/(-2) - (a - 1/2), a + 1/2)`. -/
private theorem hasMellin_poissonWeight {a s : ℂ} (ha : -(1 / 2) < a.re)
    (hs : 0 < (s / ((-2 : ℝ) : ℂ) - (a - 1 / 2)).re) :
    HasMellin (poissonWeight a) s
      ((1 / 2 : ℂ) * betaIntegral (s / ((-2 : ℝ) : ℂ) - (a - 1 / 2)) (a + 1 / 2)) := by
  unfold poissonWeight
  have h := TauCeti.hasMellin_cpow_mul_one_sub_cpow_Ioc (a := -(a - 1 / 2)) (b := a - 1 / 2)
    (s := s / ((-2 : ℝ) : ℂ)) (by simpa [sub_eq_add_neg] using hs)
    (by simp; linarith)
  have h2 := h.comp_rpow (a := -2) (by norm_num)
  convert h2 using 1
  rw [show |(-2 : ℝ)|⁻¹ = (1 / 2 : ℝ) by norm_num, Complex.real_smul, sub_eq_add_neg _ (a - 1 / 2),
    show a - 1 / 2 + 1 = a + 1 / 2 by ring]
  push_cast
  ring


/-- The Mellin transform of the Laplace transform of the Poisson weight. -/
private theorem hasMellin_laplace_poissonWeight {a z : ℂ} (ha : -(1 / 2) < a.re) (hz : 0 < z.re)
    (hza : 0 < ((1 - z) / ((-2 : ℝ) : ℂ) - (a - 1 / 2)).re) :
    HasMellin (fun x : ℝ ↦ ∫ r in Ioi (0 : ℝ), poissonWeight a r *
          (Real.exp (-(x * r)) : ℂ)) z
      ((1 / 2 : ℂ) * betaIntegral ((1 - z) / ((-2 : ℝ) : ℂ) - (a - 1 / 2)) (a + 1 / 2) *
        Gamma z) := by
  have hw := hasMellin_poissonWeight ha hza
  have he := TauCeti.hasMellin_exp_neg hz
  have h := TauCeti.hasMellin_integral_mul_comp_mul hw.1 he.1
  rwa [hw.2, he.2] at h

/-- The Mellin transform of `c ↦ c^a P(2 √c)`, where `P` is the Laplace transform of the
Poisson weight, is `Γ(a + 1/2) / (2 √π) · Γ(t) Γ(t + a)`. -/
private theorem hasMellin_cpow_smul_laplace_poissonWeight {a t : ℂ} (ha : -(1 / 2) < a.re)
    (ht : 0 < t.re) (hta : 0 < (t + a).re) :
    HasMellin (fun c : ℝ ↦ (c : ℂ) ^ a • ∫ r in Ioi (0 : ℝ), poissonWeight a r *
          (Real.exp (-(c ^ (1 / 2 : ℝ) * 2 * r)) : ℂ)) t
      (Gamma (a + 1 / 2) / (2 * √π) * (Gamma t * Gamma (t + a))) := by
  have e : (t + a) / ((1 / 2 : ℝ) : ℂ) = 2 * (t + a) := by push_cast; ring
  have hz : 0 < ((t + a) / ((1 / 2 : ℝ) : ℂ)).re := by rw [e]; simpa using hta
  have hza : 0 < ((1 - (t + a) / ((1 / 2 : ℝ) : ℂ)) / ((-2 : ℝ) : ℂ) - (a - 1 / 2)).re := by
    convert ht using 2
    rw [e]
    push_cast
    ring
  have h := HasMellin.comp_rpow (s := t + a) (a := 1 / 2)
    (HasMellin.comp_mul_right (hasMellin_laplace_poissonWeight ha hz hza) two_pos) (by norm_num)
  have h' := HasMellin.cpow_smul h
  convert h' using 1
  have hB := Gamma_mul_Gamma_eq_betaIntegral ht (by simp; linarith : 0 < (a + 1 / 2).re)
  rw [← add_assoc] at hB
  have hD := Gamma_mul_Gamma_add_half (t + a)
  rw [e, show (1 - 2 * (t + a)) / ((-2 : ℝ) : ℂ) - (a - 1 / 2) = t by push_cast; ring,
    show |(1 / 2 : ℝ)|⁻¹ = 2 by norm_num, real_smul, smul_eq_mul, div_mul_eq_mul_div,
    div_eq_iff (mul_ne_zero two_ne_zero ofReal_sqrt_pi_ne_zero)]
  push_cast
  linear_combination Gamma (t + a) * hB + betaIntegral t (a + 1 / 2) * hD +
    betaIntegral t (a + 1 / 2) * Gamma (2 * (t + a)) * √π * two_cpow_one_sub (2 * (t + a))


/-- Against `e^{-b r}` with `b > 0`, the Poisson weight is integrable. -/
private theorem integrableOn_poissonWeight_mul_exp {a : ℂ} (ha : -(1 / 2) < a.re) {b : ℝ}
    (hb : 0 < b) :
    IntegrableOn (fun r : ℝ ↦ poissonWeight a r * (Real.exp (-(b * r)) : ℂ)) (Ioi 0) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * a.re < n :=
    ⟨⌈2 * |a.re|⌉₊ + 1, by push_cast; linarith [Nat.le_ceil (2 * |a.re|), le_abs_self a.re]⟩
  have hw := (hasMellin_poissonWeight (s := 1 - n) ha (by
    rw [show (1 - (n : ℂ)) / ((-2 : ℝ) : ℂ) - (a - 1 / 2) = n / 2 - a by push_cast; ring]
    simp
    linarith)).1
  refine (hw.norm.const_mul (n.factorial / b ^ n)).mono'
    ((measurable_poissonWeight a).mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  have hexp : Real.exp (-(b * r)) ≤ n.factorial / b ^ n * r ^ (-(n : ℝ)) := by
    refine (TauCeti.exp_neg_le_factorial_div_pow (mul_pos hb hr) n).trans_eq ?_
    rw [Real.rpow_neg hr.le, Real.rpow_natCast, mul_pow]
    field_simp
  rw [norm_mul, norm_smul, norm_cpow_eq_rpow_re_of_pos hr, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  simp only [sub_sub_cancel_left, neg_re, natCast_re]
  calc ‖poissonWeight a r‖ * Real.exp (-(b * r))
      ≤ ‖poissonWeight a r‖ * (n.factorial / b ^ n * r ^ (-(n : ℝ))) := by gcongr
    _ = _ := by ring

/-- The Laplace transform `x ↦ ∫₀^∞ w(r) e^{-x r} dr` of the Poisson weight is continuous on
`(0, ∞)`. -/
private theorem continuousOn_laplace_poissonWeight {a : ℂ} (ha : -(1 / 2) < a.re) :
    ContinuousOn (fun x : ℝ ↦ ∫ r in Ioi (0 : ℝ), poissonWeight a r * (Real.exp (-(x * r)) : ℂ))
      (Ioi 0) := by
  intro x₀ (hx₀ : 0 < x₀)
  have hnhds : Ioi (x₀ / 2) ∈ 𝓝 x₀ := Ioi_mem_nhds (half_lt_self hx₀)
  refine (continuousAt_of_dominated (bound := fun r : ℝ ↦
    ‖poissonWeight a r * (Real.exp (-(x₀ / 2 * r)) : ℂ)‖) ?_ ?_
    (integrableOn_poissonWeight_mul_exp ha (half_pos hx₀)).norm ?_).continuousWithinAt
  · exact Eventually.of_forall fun x ↦
      ((measurable_poissonWeight a).mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [hnhds] with x (hx : x₀ / 2 < x)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
  · exact Eventually.of_forall fun r ↦ by fun_prop


/-- The Macdonald integral `∫₀^∞ s^{a-1} e^{-s-c/s} ds` as `c^a` times the Laplace transform of
the Poisson weight at `2 √c`, by Mellin uniqueness. -/
private theorem integral_cpow_mul_exp_neg_add_div_Ioi_eq_poissonWeight {a : ℂ}
    (ha : -(1 / 2) < a.re) {c : ℝ} (hc : 0 < c) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (a - 1) * Real.exp (-(s + c / s)) =
      2 * √π / Gamma (a + 1 / 2) * ((c : ℂ) ^ a * ∫ r in Ioi (0 : ℝ),
        poissonWeight a r * (Real.exp (-(c ^ (1 / 2 : ℝ) * 2 * r)) : ℂ)) := by
  have hΓ : Gamma (a + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hQ (t : ℂ) (ht : t.re = 1) :=
    hasMellin_integral_cpow_mul_exp_neg_add_div_Ioi (a := a) (t := t) (by rw [ht]; norm_num)
      (by simp only [add_re, ht]; linarith)
  have hP (t : ℂ) (ht : t.re = 1) := hasMellin_cpow_smul_laplace_poissonWeight ha (t := t)
    (by rw [ht]; norm_num) (by simp only [add_re, ht]; linarith)
  have hR (t : ℂ) (ht : t.re = 1) :=
    hasMellin_const_smul (hP t ht).1 (2 * √π / Gamma (a + 1 / 2))
  have hae := MellinConvergent.ae_eq_of_mellin_eq_on_verticalLine (c := 1)
    (hQ 1 (by simp)).1 (hR 1 (by simp)).1 fun t (ht : t.re = 1) ↦ by
      rw [(hQ t ht).2, (hR t ht).2, (hP t ht).2, smul_eq_mul, ← mul_assoc, div_mul_div_comm,
        mul_comm (2 * (√π : ℂ)),
        div_self (mul_ne_zero hΓ (mul_ne_zero two_ne_zero ofReal_sqrt_pi_ne_zero)), one_mul]
  have hcP : ContinuousOn (fun x : ℝ ↦ ∫ r in Ioi (0 : ℝ),
      poissonWeight a r * (Real.exp (-(x ^ (1 / 2 : ℝ) * 2 * r)) : ℂ)) (Ioi 0) :=
    (continuousOn_laplace_poissonWeight ha).comp
      (fun x (hx : 0 < x) ↦ ((Real.continuousAt_rpow_const x _ (Or.inl hx.ne')).mul
        continuousAt_const).continuousWithinAt)
      fun x (hx : 0 < x) ↦ (by positivity : 0 < x ^ (1 / 2 : ℝ) * 2)
  have hcont : ContinuousOn (fun x : ℝ ↦ 2 * √π / Gamma (a + 1 / 2) * ((x : ℂ) ^ a *
      ∫ r in Ioi (0 : ℝ), poissonWeight a r * (Real.exp (-(x ^ (1 / 2 : ℝ) * 2 * r)) : ℂ)))
      (Ioi 0) :=
    fun x (hx : 0 < x) ↦ (continuousAt_const.mul
      ((continuousAt_ofReal_cpow_const x a (Or.inr hx.ne')).mul
        ((hcP x hx).continuousAt (Ioi_mem_nhds hx)))).continuousWithinAt
  simp only [smul_eq_mul] at hae
  exact Measure.eqOn_open_of_ae_eq hae isOpen_Ioi
    (continuousOn_integral_cpow_mul_exp_neg_add_div_Ioi a) hcont hc


/-- Off `r = 1`, the Poisson weight is `(r² - 1)^{a - 1/2}` on `(1, ∞)` and zero on `(0, 1)`. -/
private theorem poissonWeight_eq_indicator (a : ℂ) {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    poissonWeight a r = (Ioi 1).indicator (fun r : ℝ ↦ ((r ^ 2 - 1 : ℝ) : ℂ) ^ (a - 1 / 2)) r := by
  have hr2 : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
    rw [Real.rpow_neg hr.le, Real.rpow_two]
  rcases hr1.lt_or_gt with h | h
  · have : 1 < (r ^ 2)⁻¹ := (one_lt_inv₀ (by positivity)).mpr (by nlinarith)
    rw [poissonWeight, indicator_of_notMem (by simpa [hr2] using fun _ ↦ this),
      indicator_of_notMem (by simpa using h.le)]
  · have hy : (r ^ 2)⁻¹ ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ (by nlinarith)⟩
    rw [poissonWeight, hr2, indicator_of_mem hy, indicator_of_mem (show r ∈ Ioi 1 from h),
      cpow_neg, ← inv_cpow_ofReal_nonneg (by positivity), ← ofReal_inv, inv_inv,
      show (1 : ℂ) - (((r ^ 2)⁻¹ : ℝ) : ℂ) = ((1 - (r ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_mul_cpow (by positivity)]
    congr 1
    push_cast
    field_simp

/-- **The Macdonald integral as a Laplace integral over `(1, ∞)`** (the integral form of
DLMF 10.32.8 for real argument). For `Re a > -1/2` and `ζ > 0`,
`∫₀^∞ s^{a - 1} e^{-s - ζ²/(4s)} ds
  = (2 √π / Γ(a + 1/2)) (ζ²/4)^a ∫₁^∞ e^{-ζ r} (r² - 1)^{a - 1/2} dr`. -/
theorem integral_cpow_mul_exp_neg_add_div_Ioi_eq_integral_Ioi_one {a : ℂ} (ha : -(1 / 2) < a.re)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (a - 1) * Real.exp (-(s + ζ ^ 2 / 4 / s)) =
      2 * √π / Gamma (a + 1 / 2) * ((ζ ^ 2 / 4 : ℝ) : ℂ) ^ a *
        ∫ r in Ioi (1 : ℝ), (Real.exp (-(ζ * r)) : ℂ) * ((r ^ 2 - 1 : ℝ) : ℂ) ^ (a - 1 / 2) := by
  have hsq : (ζ ^ 2 / 4) ^ (1 / 2 : ℝ) * 2 = ζ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div' _ (by norm_num), Real.sqrt_sq hζ.le,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  rw [integral_cpow_mul_exp_neg_add_div_Ioi_eq_poissonWeight ha (by positivity), hsq, mul_assoc]
  congr 2
  rw [← Ioi_inter_Ioi.trans (by rw [max_eq_right zero_le_one] : Ioi (max (0 : ℝ) 1) = Ioi 1),
    ← setIntegral_indicator measurableSet_Ioi]
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with r hr1 (hr : 0 < r)
  rw [poissonWeight_eq_indicator a hr hr1]
  by_cases h : r ∈ Ioi (1 : ℝ) <;> simp [h, mul_comm]


/-- The substitution `r = 1 + t/ζ`: for `ζ > 0`,
`∫₁^∞ e^{-ζ r} (r² - 1)^α dr = ζ^{-α} ζ⁻¹ e^{-ζ} ∫₀^∞ e^{-t} t^α (2 + t/ζ)^α dt`. -/
private theorem integral_Ioi_one_eq_integral_two_add {α : ℂ} {ζ : ℝ} (hζ : 0 < ζ) :
    ∫ r in Ioi (1 : ℝ), (Real.exp (-(ζ * r)) : ℂ) * ((r ^ 2 - 1 : ℝ) : ℂ) ^ α =
      (ζ : ℂ) ^ (-α) * (ζ : ℂ)⁻¹ * Real.exp (-ζ) * ∫ t in Ioi (0 : ℝ),
        (Real.exp (-t) : ℂ) * (t : ℂ) ^ α * (2 + (t : ℂ) / ζ) ^ α := by
  have h := TauCeti.integral_comp_add_mul_left_Ioi'
    (fun r : ℝ ↦ (Real.exp (-(ζ * r)) : ℂ) * ((r ^ 2 - 1 : ℝ) : ℂ) ^ α) 0 1 (inv_pos.mpr hζ)
  rw [mul_zero, add_zero] at h
  rw [← h, ← integral_smul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have he : Real.exp (-(ζ * (1 + ζ⁻¹ * t))) = Real.exp (-t) * Real.exp (-ζ) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hsq : (1 + ζ⁻¹ * t) ^ 2 - 1 = ζ⁻¹ * (t * (2 + t / ζ)) := by
    field_simp
    ring
  rw [he, hsq, real_smul]
  simp only [ofReal_mul, ofReal_mul_cpow (inv_pos.mpr hζ).le, ofReal_mul_cpow ht.le]
  simp only [ofReal_inv, inv_cpow_ofReal_nonneg hζ.le, cpow_neg]
  push_cast
  ring


/-- `(ζ²/4)^a ζ^{-(a - 1/2)} ζ⁻¹ = 2^{-2a} ζ^{a - 1/2}` for `ζ > 0`. -/
private theorem cpow_mul_cpow_mul_inv {a : ℂ} {ζ : ℝ} (hζ : 0 < ζ) :
    ((ζ ^ 2 / 4 : ℝ) : ℂ) ^ a * ((ζ : ℂ) ^ (-(a - 1 / 2)) * (ζ : ℂ)⁻¹) =
      (2 : ℂ) ^ (-(2 * a)) * (ζ : ℂ) ^ (a - 1 / 2) := by
  have hc {x : ℝ} (hx : 0 < x) (w : ℂ) : (x : ℂ) ^ w = cexp (Real.log x * w) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ofReal_log hx.le]
  have hinv : (ζ : ℂ)⁻¹ = cexp (-(Real.log ζ : ℂ)) := by
    rw [exp_neg, ofReal_log hζ.le, exp_log (ofReal_ne_zero.mpr hζ.ne')]
  have h2 : (2 : ℂ) ^ (-(2 * a)) = cexp (Real.log 2 * (-(2 * a))) := by
    rw [← hc two_pos]
    norm_num
  have hlog : Real.log (ζ ^ 2 / 4) = 2 * Real.log ζ - 2 * Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [hc (by positivity), hc hζ, hc hζ, hinv, h2, hlog, ← exp_add, ← exp_add, ← exp_add]
  congr 1
  push_cast
  ring

/-- **The Macdonald integral in Laplace form** (DLMF 10.32.8 for real argument, after the
substitution `r = 1 + t/ζ`). For `Re a > -1/2` and `ζ > 0`,
`∫₀^∞ s^{a - 1} e^{-s - ζ²/(4s)} ds = (2^{1 - 2a} √π / Γ(a + 1/2)) ζ^{a - 1/2} e^{-ζ}
  · ∫₀^∞ e^{-t} t^{a - 1/2} (2 + t/ζ)^{a - 1/2} dt`. -/
theorem integral_cpow_mul_exp_neg_add_div_Ioi_eq_integral_two_add {a : ℂ}
    (ha : -(1 / 2) < a.re) {ζ : ℝ} (hζ : 0 < ζ) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (a - 1) * Real.exp (-(s + ζ ^ 2 / 4 / s)) =
      (2 : ℂ) ^ (1 - 2 * a) * √π / Gamma (a + 1 / 2) * (ζ : ℂ) ^ (a - 1 / 2) * Real.exp (-ζ) *
        ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1 / 2) *
          (2 + (t : ℂ) / ζ) ^ (a - 1 / 2) := by
  have h := cpow_mul_cpow_mul_inv (a := a) hζ
  rw [integral_cpow_mul_exp_neg_add_div_Ioi_eq_integral_Ioi_one ha hζ,
    integral_Ioi_one_eq_integral_two_add hζ, two_cpow_one_sub]
  linear_combination (2 * √π / Gamma (a + 1 / 2) * Real.exp (-ζ) * ∫ t in Ioi (0 : ℝ),
    (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1 / 2) * (2 + (t : ℂ) / ζ) ^ (a - 1 / 2)) * h

/-- The factor `2` in the kernel: `∫ e^{-t} t^α (2 + t/z)^α dt = 2^α ∫ e^{-t} t^α (1 + t/(2z))^α dt`
over `(0, ∞)`. -/
theorem integral_two_add_div_cpow (α z : ℂ) :
    ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ α * (2 + (t : ℂ) / z) ^ α =
      2 ^ α * ∫ t in Ioi (0 : ℝ),
        (Real.exp (-t) : ℂ) * (t : ℂ) ^ α * (1 + (t : ℂ) / (2 * z)) ^ α := by
  rw [← integral_const_mul]
  congr 1 with t
  have h : 2 + (t : ℂ) / z = ((2 : ℝ) : ℂ) * (1 + (t : ℂ) / (2 * z)) := by
    push_cast
    rw [mul_add, mul_one, ← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero]
  rw [h, ofReal_mul_cpow zero_le_two, ofReal_ofNat]
  ring


/-- On `[m, 2 + t/r]` with `m > 0`, `x^p` is at most `m^p + (2 + r⁻¹)^{p⁺} (1 + t^{p⁺})`, where
`p⁺ = max p 0`: for `p ≤ 0` use the lower end, for `p ≥ 0` the upper end and
`2 + t/r ≤ (2 + r⁻¹) max 1 t`. -/
private theorem rpow_le_of_le_two_add_div {m r t x : ℝ} (p : ℝ) (hm : 0 < m) (hr : 0 < r)
    (ht : 0 ≤ t) (hlo : m ≤ x) (hhi : x ≤ 2 + t / r) :
    x ^ p ≤ m ^ p + (2 + r⁻¹) ^ max p 0 * (1 + t ^ max p 0) := by
  have hm' := Real.rpow_nonneg hm.le p
  have hK := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 + r⁻¹) (max p 0)
  have htq := Real.rpow_nonneg ht (max p 0)
  rcases le_total p 0 with hp | hp
  · nlinarith [Real.rpow_le_rpow_of_nonpos hm hlo hp]
  rw [max_eq_left hp] at hK htq ⊢
  have h1 := Real.rpow_le_rpow (hm.le.trans hlo) hhi hp
  rcases le_total t 1 with ht1 | ht1
  · have : (2 + t / r) ^ p ≤ (2 + r⁻¹) ^ p := by
      gcongr
      rw [div_eq_mul_inv]
      nlinarith [inv_pos.2 hr]
    nlinarith
  · have : (2 + t / r) ^ p ≤ (2 + r⁻¹) ^ p * t ^ p := by
      rw [← Real.mul_rpow (by positivity) ht]
      gcongr
      rw [div_eq_mul_inv]
      nlinarith [inv_pos.2 hr]
    nlinarith

/-- If `|arg w| ≤ π - δ` with `δ ≥ 0` and `t > 0`, then `2 sin (δ/2) ≤ ‖2 + t/w‖`. -/
private theorem two_mul_sin_le_norm_two_add_div {w : ℂ} {δ t : ℝ} (hδ : 0 ≤ δ)
    (hw : |arg w| ≤ π - δ) (ht : 0 < t) : 2 * Real.sin (δ / 2) ≤ ‖2 + (t : ℂ) / w‖ := by
  have h := sin_half_mul_norm_add_le_norm_add_ofReal_of_abs_arg_le hδ
    (by rw [abs_arg_ofReal_div w ht]; exact hw) 2
  rw [add_comm]
  push_cast at h
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (x := δ / 2) (by linarith)
    (by linarith [abs_nonneg (arg w), Real.pi_pos])
  nlinarith [norm_nonneg ((t : ℂ) / w)]

/-- **Holomorphy of the Laplace integral.** For `Re a > -1/2`, the Laplace integral
`w ↦ ∫₀^∞ e^{-t} t^{a - 1/2} (2 + t/w)^{a - 1/2} dt` of
`Complex.integral_cpow_mul_exp_neg_add_div_Ioi_eq_integral_two_add` is holomorphic on the slit
plane. Near a point `w₀` of the slit plane, `|arg (t/w)| = |arg w|` stays below some `π - δ` and
`‖w‖` stays above `‖w₀‖/2`, so `2 sin (δ/2) ≤ ‖2 + t/w‖ ≤ 2 + 2t/‖w₀‖` and the integrand is
dominated by Gamma integrands. -/
theorem analyticOnNhd_integral_exp_neg_mul_cpow_mul_two_add_div_cpow_Ioi {a : ℂ}
    (ha : -(1 / 2) < a.re) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ ∫ t in Ioi (0 : ℝ),
      (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1 / 2) * (2 + t / w) ^ (a - 1 / 2)) slitPlane := by
  set p := (a - 1 / 2).re with hpdef
  have hp : -1 < p := by simp [hpdef]; linarith
  have hG {s : ℝ} (hs : -1 < s) :
      IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ s) (Ioi 0) := by
    simpa using Real.GammaIntegral_convergent (s := s + 1) (by linarith)
  have hmem {w : ℂ} (hw : w ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) : 2 + (t : ℂ) / w ∈ slitPlane := by
    exact_mod_cast TauCeti.ofReal_add_ofReal_div_mem_slitPlane two_pos ht hw
  refine TauCeti.analyticOnNhd_integral_of_dominated isOpen_slitPlane
    (fun w hw ↦ ContinuousOn.aestronglyMeasurable (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi)
    (fun w₀ hw₀ ↦ ?_) ?_
  · exact ((by fun_prop : Continuous fun t : ℝ ↦ (Real.exp (-t) : ℂ)).continuousAt.mul
      ((continuousAt_ofReal_cpow_const t _ (Or.inr ht.ne')))).mul
      ((continuousAt_const.add (continuous_ofReal.continuousAt.div_const w)).cpow
        continuousAt_const (hmem hw ht.le)) |>.continuousWithinAt
  · have harg₀ := abs_arg_lt_pi_of_mem_slitPlane hw₀
    set δ := (π - |arg w₀|) / 2 with hδ
    have hδ0 : 0 < δ := by linarith
    have hm0 : 0 < 2 * Real.sin (δ / 2) := mul_pos two_pos <|
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [abs_nonneg (arg w₀)])
    have hr0 : 0 < ‖w₀‖ / 2 := half_pos (norm_pos_iff.2 (slitPlane_ne_zero hw₀))
    set q := max p 0
    refine ⟨{w | w ∈ slitPlane ∧ |arg w| < π - δ} ∩ {w | ‖w₀‖ / 2 < ‖w‖},
      ((isOpen_slitPlane_inter_abs_arg_lt _).inter (isOpen_lt continuous_const
        continuous_norm)).mem_nhds ⟨⟨hw₀, by linarith⟩, by simp [slitPlane_ne_zero hw₀]⟩,
      fun t ↦ Real.exp (π * |(a - 1 / 2).im|) *
        ((2 * Real.sin (δ / 2)) ^ p * (Real.exp (-t) * t ^ p) + (2 + (‖w₀‖ / 2)⁻¹) ^ q *
          (Real.exp (-t) * t ^ p + Real.exp (-t) * t ^ (p + q))), ?_, ?_⟩
    · exact (((hG hp).const_mul _).add (((hG hp).add
        (hG (by linarith [le_max_right p 0]))).const_mul _)).const_mul _
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w ⟨⟨_, hwδ⟩, hwr⟩
    have hlo := two_mul_sin_le_norm_two_add_div hδ0.le hwδ.le ht
    have hhi : ‖2 + (t : ℂ) / w‖ ≤ 2 + t / (‖w₀‖ / 2) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, norm_real, Real.norm_of_nonneg ht.le, Complex.norm_two]
      gcongr
      exact le_of_lt hwr
    have hpow := rpow_le_of_le_two_add_div p hm0 hr0 ht.le hlo hhi
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      norm_cpow_eq_rpow_re_of_pos ht, ← hpdef, Real.rpow_add ht]
    calc Real.exp (-t) * t ^ p * ‖(2 + (t : ℂ) / w) ^ (a - 1 / 2)‖
        ≤ Real.exp (-t) * t ^ p * (((2 * Real.sin (δ / 2)) ^ p + (2 + (‖w₀‖ / 2)⁻¹) ^ q *
            (1 + t ^ q)) * Real.exp (π * |(a - 1 / 2).im|)) := by
          gcongr
          exact (norm_cpow_le_mul_exp _ _).trans (by gcongr)
      _ = _ := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w hw
    exact ((differentiableAt_const _).mul (((differentiableAt_const _).add
      ((differentiableAt_const _).div differentiableAt_id (slitPlane_ne_zero hw))).cpow_const
        (hmem hw ht.le))).differentiableWithinAt

end Complex
