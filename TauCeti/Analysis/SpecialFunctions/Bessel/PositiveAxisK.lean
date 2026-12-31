/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Calculus.Deriv.Growth
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import TauCeti.Analysis.SpecialFunctions.MacdonaldIntegral
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Topology.Algebra.Order.Field

/-!
# The K-Bessel kernel on the positive axis

For a complex order `ν` and a real argument `c`, this file defines

`K_ν(c) = ½ ∫₀^∞ exp(−c (u + u⁻¹) / 2) exp(ν log u) du / u`,

the modified Bessel function of the second kind (Macdonald's function) on the positive axis
`c > 0`, in the integral form of DLMF 10.32.10 after the substitution `t = c / (2u)`. For `c > 0`
the integral converges absolutely, because the factor `exp(−c (u + u⁻¹) / 2)` vanishes to
infinite order at both ends of `(0, ∞)`; for `c ≤ 0` it diverges, and `K_ν(c) = 0`.

The definition is half the Mellin transform at `ν` of `u ↦ exp(−(c / 2)(u + u⁻¹))`, and most of
its theory is read off from that. The substitution `u = e^t` gives
`K_ν(c) = ½ ∫_ℝ e^{ν t} e^{−c cosh t} dt`, and pairing `t` with `−t` gives Schläfli's cosh
form `K_ν(c) = ∫₀^∞ e^{−c cosh t} cosh(ν t) dt` (DLMF 10.32.9). The symmetry `u ↦ u⁻¹` of the
kernel gives the evenness `K_{−ν} = K_ν` (DLMF 10.27.3). For real order the integrand is
positive, so `K_σ(c)` is real and positive for `c > 0`, and `|K_ν(c)| ≤ K_{Re ν}(c)`. With
`cosh t ≥ 1 + t² / 2` the full-line form is dominated by a Gaussian integral, which gives the
decay `|K_ν(c)| ≤ (π / (2c))^{1/2} e^{(Re ν)² / (2c) − c}`, and the substitution
`s = 2 sinh(t / 2)` evaluates the half-integer order `K_{1/2}(c) = (π / (2c))^{1/2} e^{−c}`
(DLMF 10.39.2). Finally, the Mellin transform is holomorphic in its variable wherever it
converges, so `ν ↦ K_ν(c)` is entire, and its `j`-th derivative inserts `(log u)^j` into the
defining integral.

Conjugating the order conjugates the kernel, so with `K_{−ν} = K_ν` the value `K_{ir}(c)` is real
for real `r`. For a real order `σ`, pairing `t` with `−t` gives the even form
`K_σ(c) = ½ ∫_ℝ cosh(σ t) e^{−c cosh t} dt`, whose weight grows with `|σ|`; hence
`K_σ(c) ≤ K_τ(c)` when `|σ| ≤ |τ|`, and `K_σ(c) ≤ K_{1/2}(c) = (π / (2c))^{1/2} e^{−c}` when
`|σ| ≤ 1/2`. Schläfli's integral is a Macdonald integral, which gives the form
`K_ν(c) = ½ (c / 2)^{−ν} ∫₀^∞ s^{ν − 1} e^{−s − c² / (4s)} ds` (DLMF 10.32.10). From it the
Mellin transform of `K_ν` is `∫₀^∞ K_ν(y) y^{s − 1} dy = 2^{s − 2} Γ((s + ν) / 2) Γ((s − ν) / 2)`
for `|Re ν| < Re s` (DLMF 10.43.19), and for `Re ν > 0` the behaviour at `0` is
`K_ν(c) ~ ½ Γ(ν) (c / 2)^{−ν}` (DLMF 10.30.2), since the Macdonald integral tends to Euler's
integral for `Γ(ν)`.

The kernel `K_ν(c)` at `c = 2π |n| y` is the Bessel factor of the nonconstant Fourier
coefficients of the nonholomorphic Eisenstein series for `SL₂(ℤ)`, and of Maass forms; its
Mellin transform produces the archimedean gamma factors of their `L`-functions. On the positive
axis it agrees with Macdonald's function `K_ν(z)`, which is holomorphic on the plane cut along
`(−∞, 0]`.

## Main definitions

* `Complex.positiveAxisBesselK`: the K-Bessel kernel `K_ν(c)`.

## Main results

* `Complex.integrableOn_positiveAxisBesselK_integrand`, `Complex.positiveAxisBesselK_of_nonpos`:
  the defining integral converges absolutely for `c > 0`, and `K_ν(c) = 0` for `c ≤ 0`.
* `Complex.positiveAxisBesselK_eq_mellin`, `Complex.positiveAxisBesselK_eq_integral`,
  `Complex.positiveAxisBesselK_eq_integral_cosh`: the Mellin form, the full-line form
  `½ ∫_ℝ e^{ν t} e^{−c cosh t} dt` and the cosh form (DLMF 10.32.9).
* `Complex.positiveAxisBesselK_neg`: `K_{−ν}(c) = K_ν(c)` (DLMF 10.27.3).
* `Complex.positiveAxisBesselK_eq_of_sq_eq`: `K_μ(c) = K_ν(c)` whenever `μ² = ν²`.
* `Complex.positiveAxisBesselK_ofReal_eq_integral`, `Complex.im_positiveAxisBesselK_ofReal`,
  `Complex.re_positiveAxisBesselK_ofReal_pos`: `K_σ(c)` is real for real `σ`, and positive for
  `c > 0`.
* `Complex.norm_positiveAxisBesselK_le`: `|K_ν(c)| ≤ K_{Re ν}(c)`.
* `Complex.positiveAxisBesselK_conj`, `Complex.im_positiveAxisBesselK_ofReal_mul_I`:
  `K_{conj ν}(c)` is the conjugate of `K_ν(c)`, and `K_{ir}(c)` is real for real `r`.
* `Complex.re_positiveAxisBesselK_ofReal_le_of_abs_le`,
  `Complex.re_positiveAxisBesselK_ofReal_le_sqrt_mul_exp`: `K_σ(c) ≤ K_τ(c)` for real orders
  with `|σ| ≤ |τ|`, and `K_σ(c) ≤ (π / (2c))^{1/2} e^{−c}` for `|σ| ≤ 1/2`.
* `Complex.norm_positiveAxisBesselK_le_sqrt_mul_exp`,
  `Complex.norm_positiveAxisBesselK_le_rpow_mul_exp`, `Complex.exists_norm_positiveAxisBesselK_le`:
  the decay `|K_ν(x)| ≤ C x^{−1/2} e^{−x}` for `x ≥ 1`, uniformly for `ν` with bounded real part.
* `Complex.positiveAxisBesselK_one_half`: `K_{1/2}(c) = (π / (2c))^{1/2} e^{−c}` (DLMF 10.39.2).
* `Complex.positiveAxisBesselK_three_halves`: `K_{3/2}(c) = (1 + 1/c) K_{1/2}(c)`.
* `Complex.differentiable_positiveAxisBesselK`, `Complex.hasDerivAt_positiveAxisBesselK`,
  `Complex.iteratedDeriv_positiveAxisBesselK`: `ν ↦ K_ν(c)` is entire, and its `j`-th
  derivative is `½ ∫₀^∞ (log u)^j exp(−c (u + u⁻¹) / 2) exp(ν log u) du / u`.
* `Complex.hasDerivAt_positiveAxisBesselK_arg`: `c ↦ K_ν(c)` has derivative
  `−(K_{ν+1}(c) + K_{ν−1}(c))/2` for `c ≠ 0` (DLMF 10.29.2).
* `Complex.hasDerivAt_deriv_positiveAxisBesselK`: `K_ν′` has derivative
  `−(K_{ν+1}′(c) + K_{ν−1}′(c))/2` at `c ≠ 0`.
* `Complex.exists_norm_positiveAxisBesselK_and_norm_deriv_le_exp`: `|K_ν(x)|` and `|K_ν′(x)|` are
  at most `C e^{−x}` for `x ≥ 1`.
* `Complex.positiveAxisBesselK_add_one_sub_sub_one`:
  `c (K_{ν+1}(c) − K_{ν−1}(c)) = 2νK_ν(c)` (DLMF 10.29.1).
* `Complex.re_positiveAxisBesselK_add_one_sub_sub_one`: the real part of this recurrence
  at a real order.
* `Complex.hasDerivAt_cpow_mul_positiveAxisBesselK`,
  `Complex.hasDerivAt_rpow_mul_re_positiveAxisBesselK`: `x^ν K_ν(x)` has derivative
  `−x^ν K_{ν−1}(x)` for `x ≠ 0` (DLMF 10.29.4), and the real part at a real order.
* `Complex.positiveAxisBesselK_ode`: the modified Bessel equation in the real argument
  (DLMF 10.25.1) for arbitrary complex order at positive real arguments, and for the zero
  extension at nonpositive arguments.
* `Complex.positiveAxisBesselK_eq_cpow_mul_integral`: the Macdonald form (DLMF 10.32.10).
* `Complex.hasMellin_positiveAxisBesselK`: the Mellin transform
  `2^{s − 2} Γ((s + ν) / 2) Γ((s − ν) / 2)` for `|Re ν| < Re s` (DLMF 10.43.19).
* `Complex.tendsto_cpow_mul_positiveAxisBesselK_nhdsGT_zero`: `(c / 2)^ν K_ν(c) → Γ(ν) / 2` as
  `c → 0⁺`, for `Re ν > 0` (DLMF 10.30.2);
  `Complex.tendsto_rpow_mul_re_positiveAxisBesselK_nhdsGT_zero` is the real part at a real order.
* `Complex.isEquivalent_re_positiveAxisBesselK_zero_neg_log_nhdsGT_zero`:
  `K_0(c) ~ −log c` as `c → 0⁺`
  (DLMF 10.30.3).

## References

* NIST *Digital Library of Mathematical Functions*, equations 10.25.1, 10.27.3, 10.29.1,
  10.29.2, 10.29.4, 10.30.2, 10.30.3, 10.32.9, 10.32.10, 10.39.2 and 10.43.19,
  <https://dlmf.nist.gov/10.25>, <https://dlmf.nist.gov/10.27>, <https://dlmf.nist.gov/10.29>,
  <https://dlmf.nist.gov/10.30>, <https://dlmf.nist.gov/10.32>, <https://dlmf.nist.gov/10.39>,
  <https://dlmf.nist.gov/10.43>.
* G. N. Watson, *A Treatise on the Theory of Bessel Functions*, 2nd ed., Cambridge University
  Press, 1944, §§3.7, 6.22.
-/

public section

noncomputable section

open Real Set MeasureTheory Filter Topology Asymptotics ComplexConjugate
open Complex hiding exp continuous_exp

namespace Complex

/-- The **K-Bessel kernel** `K_ν(c) = ½ ∫₀^∞ exp(−c (u + u⁻¹) / 2) exp(ν log u) du / u` for a
complex order `ν` and a real argument `c`, with the real logarithm on `u > 0`. This is the modified
Bessel function of the second kind on the positive axis `c > 0`; for `c ≤ 0` the integral
diverges and the value is `0`. -/
def positiveAxisBesselK (ν : ℂ) (c : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ∫ u : ℝ in Ioi 0,
    cexp (-(c : ℂ) * ((u : ℂ) + (u : ℂ)⁻¹) / 2) * cexp (ν * (Real.log u : ℂ)) / (u : ℂ)

theorem positiveAxisBesselK_def (ν : ℂ) (c : ℝ) :
    positiveAxisBesselK ν c = (1 / 2 : ℂ) * ∫ u : ℝ in Ioi 0,
      cexp (-(c : ℂ) * ((u : ℂ) + (u : ℂ)⁻¹) / 2) * cexp (ν * (Real.log u : ℂ)) / (u : ℂ) :=
  (rfl)

/-- On `(0, ∞)` the integrand of `positiveAxisBesselK` is the Mellin integrand of
`u ↦ exp(−(c / 2)(u + u⁻¹))` at `ν`. -/
private lemma integrand_eq_cpow_smul (ν : ℂ) (c : ℝ) {u : ℝ} (hu : 0 < u) :
    cexp (-(c : ℂ) * ((u : ℂ) + (u : ℂ)⁻¹) / 2) * cexp (ν * (Real.log u : ℂ)) / (u : ℂ) =
      (u : ℂ) ^ (ν - 1) • ((Real.exp (-(c / 2 * (u + u⁻¹))) : ℝ) : ℂ) := by
  have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  rw [smul_eq_mul, cpow_sub _ _ hu', cpow_one, cpow_def_of_ne_zero hu', ← ofReal_log hu.le,
    ofReal_exp]
  push_cast
  ring_nf

/-- **The Mellin form.** `K_ν(c)` is half the Mellin transform at `ν` of
`u ↦ exp(−(c / 2)(u + u⁻¹))`. -/
theorem positiveAxisBesselK_eq_mellin (ν : ℂ) (c : ℝ) :
    positiveAxisBesselK ν c =
      1 / 2 * mellin (fun u : ℝ ↦ ((Real.exp (-(c / 2 * (u + u⁻¹))) : ℝ) : ℂ)) ν := by
  rw [positiveAxisBesselK, mellin]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ integrand_eq_cpow_smul ν c hu

/-- For `c > 0` the integral defining `K_ν(c)` converges absolutely. -/
theorem integrableOn_positiveAxisBesselK_integrand (ν : ℂ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦
      cexp (-(c : ℂ) * ((u : ℂ) + (u : ℂ)⁻¹) / 2) * cexp (ν * (Real.log u : ℂ)) / (u : ℂ))
      (Ioi 0) :=
  IntegrableOn.congr_fun (mellinConvergent_exp_neg_mul_add_inv hc ν)
    (fun _ hu ↦ (integrand_eq_cpow_smul ν c hu).symm) measurableSet_Ioi

/-- **The full-line form.** The substitution `u = e^t` gives
`K_ν(c) = ½ ∫_ℝ e^{ν t} e^{−c cosh t} dt`, for every `c`. -/
theorem positiveAxisBesselK_eq_integral (ν : ℂ) (c : ℝ) :
    positiveAxisBesselK ν c =
      1 / 2 * ∫ t : ℝ, cexp (ν * t) * cexp (-((c : ℂ) * Real.cosh t)) := by
  rw [positiveAxisBesselK_eq_mellin, mellin_exp_neg_mul_add_inv, ← integral_neg_eq_self]
  simp only [ofReal_neg, Real.cosh_neg, neg_mul_neg]

/-- **Schläfli's cosh form** (DLMF 10.32.9): for `c > 0`,
`K_ν(c) = ∫₀^∞ e^{−c cosh t} cosh(ν t) dt`. -/
theorem positiveAxisBesselK_eq_integral_cosh (ν : ℂ) {c : ℝ} (hc : 0 < c) :
    positiveAxisBesselK ν c =
      ∫ t in Ioi (0 : ℝ), cexp (-((c : ℂ) * Real.cosh t)) * Complex.cosh (ν * t) := by
  rw [positiveAxisBesselK_eq_integral,
    integral_exp_mul_mul_exp_neg_mul_cosh (by simpa using hc)]
  ring

/-- **Evenness in the order** (DLMF 10.27.3): `K_{−ν}(c) = K_ν(c)`, from the symmetry
`u ↦ u⁻¹` of the kernel `exp(−(c / 2)(u + u⁻¹))`. -/
@[simp]
theorem positiveAxisBesselK_neg (ν : ℂ) (c : ℝ) :
    positiveAxisBesselK (-ν) c = positiveAxisBesselK ν c := by
  rw [positiveAxisBesselK_eq_mellin, positiveAxisBesselK_eq_mellin, ← mellin_comp_inv]
  simp only [inv_inv, add_comm]

/-- Orders with equal squares give the same kernel: `K_μ(c) = K_ν(c)` whenever `μ² = ν²`, since
then `μ = ±ν` and `K` is even in the order. -/
theorem positiveAxisBesselK_eq_of_sq_eq {μ ν : ℂ} (h : μ ^ 2 = ν ^ 2) (c : ℝ) :
    positiveAxisBesselK μ c = positiveAxisBesselK ν c := by
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 h
  · rfl
  · exact positiveAxisBesselK_neg ν c

/-! ### The kernels `(log u)^j e^{−(c / 2)(u + u⁻¹)}` -/

/-- The Mellin integrand `(log u)^j e^{−(c / 2)(u + u⁻¹)}` of the `j`-th derivative in the order of
`2 K_ν(c)`. -/
private def logPowKernel (j : ℕ) (c : ℝ) (u : ℝ) : ℂ :=
  Real.log u ^ j • ((Real.exp (-(c / 2 * (u + u⁻¹))) : ℝ) : ℂ)

private lemma logPowKernel_zero (c : ℝ) :
    logPowKernel 0 c = fun u : ℝ ↦ ((Real.exp (-(c / 2 * (u + u⁻¹))) : ℝ) : ℂ) := by
  ext u
  simp [logPowKernel]

/-- The Mellin transform of `logPowKernel j c` is the defining integral of `2 K_ν(c)` with
`(log u)^j` inserted. -/
private lemma mellin_logPowKernel (j : ℕ) (ν : ℂ) (c : ℝ) :
    mellin (logPowKernel j c) ν = ∫ u : ℝ in Ioi 0, (Real.log u : ℂ) ^ j *
      (cexp (-(c : ℂ) * ((u : ℂ) + (u : ℂ)⁻¹) / 2) * cexp (ν * (Real.log u : ℂ)) / (u : ℂ)) := by
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  rw [integrand_eq_cpow_smul ν c hu, logPowKernel, smul_comm, real_smul, ofReal_pow]

/-- For `c ≤ 0` the Mellin transform of `logPowKernel j c` diverges everywhere, so it is `0`: in
logarithmic coordinates `u = e^{−t}` its integrand has modulus at least `1` on a half-line. -/
private lemma mellin_logPowKernel_of_nonpos (j : ℕ) {c : ℝ} (hc : c ≤ 0) (ν : ℂ) :
    mellin (logPowKernel j c) ν = 0 := by
  rw [TauCeti.mellin_eq_integral_exp_smul]
  refine integral_undef fun hF ↦ ?_
  set S : Set ℝ := if 0 ≤ ν.re then Iic (-1) else Ici 1
  have hsub : S ⊆ {t | 1 ≤ ‖cexp (-ν * t) • logPowKernel j c (Real.exp (-t))‖} := by
    intro t ht
    have h1 : 1 ≤ |t| ∧ 0 ≤ -(ν.re * t) := by
      simp only [S] at ht
      split_ifs at ht with h
      · exact ⟨by rw [abs_of_neg (by linarith [mem_Iic.mp ht])]; linarith [mem_Iic.mp ht],
          by nlinarith [mem_Iic.mp ht]⟩
      · exact ⟨by rw [abs_of_pos (by linarith [mem_Ici.mp ht])]; exact mem_Ici.mp ht,
          by nlinarith [mem_Ici.mp ht]⟩
    have hexp : 0 ≤ -(c / 2 * (Real.exp (-t) + (Real.exp (-t))⁻¹)) :=
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    simp only [mem_ofPred_eq, logPowKernel, norm_smul, Complex.norm_exp, neg_mul, neg_re, mul_re,
      ofReal_re, ofReal_im, mul_zero, sub_zero, Real.log_exp, norm_pow, Real.norm_eq_abs, abs_neg,
      norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp h1.2)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1.1) (Real.one_le_exp hexp))
  have h := (measure_mono hsub).trans_lt (hF.measure_norm_ge_lt_top one_pos)
  simp only [S] at h
  split_ifs at h <;> simp [Real.volume_Ici, Real.volume_Iic] at h

/-- For `c ≤ 0` the defining integral diverges, and `K_ν(c) = 0`. -/
theorem positiveAxisBesselK_of_nonpos (ν : ℂ) {c : ℝ} (hc : c ≤ 0) :
    positiveAxisBesselK ν c = 0 := by
  rw [positiveAxisBesselK_eq_mellin, ← logPowKernel_zero, mellin_logPowKernel_of_nonpos 0 hc,
    mul_zero]

/-- `(π / (c / 2))^{1/2} = 2 (π / (2c))^{1/2}`, the constant of the Gaussian integrals below. -/
private lemma sqrt_pi_div_half (c : ℝ) : √(π / (c / 2)) = 2 * √(π / (2 * c)) := by
  rw [show π / (c / 2) = 2 ^ 2 * (π / (2 * c)) by field_simp,
    Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]

/-- For a real order `σ`, `K_σ(c)` is the real number `½ ∫_ℝ e^{σ t} e^{−c cosh t} dt`. -/
theorem positiveAxisBesselK_ofReal_eq_integral (σ c : ℝ) :
    positiveAxisBesselK σ c =
      ((1 / 2 * ∫ t : ℝ, Real.exp (σ * t) * Real.exp (-(c * Real.cosh t)) : ℝ) : ℂ) := by
  rw [positiveAxisBesselK_eq_integral, ofReal_mul, ← integral_complex_ofReal]
  push_cast
  ring_nf

/-- For a real order `σ`, `K_σ(c)` is real. -/
@[simp]
theorem im_positiveAxisBesselK_ofReal (σ c : ℝ) : (positiveAxisBesselK σ c).im = 0 := by
  rw [positiveAxisBesselK_ofReal_eq_integral, ofReal_im]

/-- For a real order `σ` and `c > 0`, `K_σ(c)` is positive. -/
theorem re_positiveAxisBesselK_ofReal_pos (σ : ℝ) {c : ℝ} (hc : 0 < c) :
    0 < (positiveAxisBesselK σ c).re := by
  rw [positiveAxisBesselK_ofReal_eq_integral, ofReal_re]
  refine mul_pos one_half_pos ((integral_pos_iff_support_of_nonneg (fun _ ↦ by positivity)
    (Real.integrable_exp_mul_mul_exp_neg_mul_cosh σ hc)).mpr ?_)
  rw [Function.support_eq_univ (fun t ↦ by positivity), Measure.measure_univ_pos]
  exact NeZero.ne volume

/-- `|K_ν(c)| ≤ K_{Re ν}(c)`: the modulus of the kernel is bounded by the kernel of the real
part of the order. -/
theorem norm_positiveAxisBesselK_le (ν : ℂ) (c : ℝ) :
    ‖positiveAxisBesselK ν c‖ ≤ (positiveAxisBesselK ν.re c).re := by
  rw [positiveAxisBesselK_ofReal_eq_integral, ofReal_re, positiveAxisBesselK_eq_integral,
    norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)).trans_eq ?_
  congr 1
  · norm_num
  · refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp [Complex.norm_exp]

/-- **Conjugation of the order.** For real `c`, `K_{conj ν}(c)` is the complex conjugate of
`K_ν(c)`. -/
theorem positiveAxisBesselK_conj (ν : ℂ) (c : ℝ) :
    positiveAxisBesselK (conj ν) c = conj (positiveAxisBesselK ν c) := by
  rw [positiveAxisBesselK_eq_integral, positiveAxisBesselK_eq_integral, map_mul, ← integral_conj]
  congr 1
  · rw [map_div₀, map_one, map_ofNat]
  · refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [map_mul, ← exp_conj, map_neg, conj_ofReal]

/-- For real `r`, `K_{ir}(c)` is real: conjugation sends the order `ir` to `−ir`, and
`K_{−ν} = K_ν`. -/
@[simp]
theorem im_positiveAxisBesselK_ofReal_mul_I (r c : ℝ) :
    (positiveAxisBesselK (r * I) c).im = 0 := by
  rw [← conj_eq_iff_im, ← positiveAxisBesselK_conj]
  simp

/-- For a real order `σ` and `c > 0`, `K_σ(c) = ½ ∫_ℝ cosh(σ t) e^{−c cosh t} dt`, by pairing `t`
with `−t` in the full-line form. -/
private lemma re_positiveAxisBesselK_ofReal_eq_integral_cosh (σ : ℝ) {c : ℝ} (hc : 0 < c) :
    (positiveAxisBesselK σ c).re =
      1 / 2 * ∫ t : ℝ, Real.cosh (σ * t) * Real.exp (-(c * Real.cosh t)) := by
  have hK := positiveAxisBesselK_ofReal_eq_integral σ c
  have hK' := positiveAxisBesselK_ofReal_eq_integral (-σ) c
  rw [ofReal_neg, positiveAxisBesselK_neg, hK, ofReal_inj] at hK'
  have hsum : (∫ t : ℝ, Real.exp (σ * t) * Real.exp (-(c * Real.cosh t))) +
      ∫ t : ℝ, Real.exp (-σ * t) * Real.exp (-(c * Real.cosh t)) =
      2 * ∫ t : ℝ, Real.cosh (σ * t) * Real.exp (-(c * Real.cosh t)) := by
    rw [← integral_add (Real.integrable_exp_mul_mul_exp_neg_mul_cosh _ hc)
      (Real.integrable_exp_mul_mul_exp_neg_mul_cosh _ hc), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [Real.cosh_eq (σ * t)]
    ring_nf
  rw [hK, ofReal_re]
  linarith

/-- **Monotonicity in a real order.** For real orders with `|σ| ≤ |τ|`, `K_σ(c) ≤ K_τ(c)`: in the
even form `½ ∫_ℝ cosh(σ t) e^{−c cosh t} dt` the weight `cosh(σ t)` increases with `|σ|`. -/
theorem re_positiveAxisBesselK_ofReal_le_of_abs_le {σ τ : ℝ} (h : |σ| ≤ |τ|) (c : ℝ) :
    (positiveAxisBesselK σ c).re ≤ (positiveAxisBesselK τ c).re := by
  rcases le_or_gt c 0 with hc | hc
  · simp [positiveAxisBesselK_of_nonpos _ hc]
  rw [re_positiveAxisBesselK_ofReal_eq_integral_cosh σ hc,
    re_positiveAxisBesselK_ofReal_eq_integral_cosh τ hc]
  refine mul_le_mul_of_nonneg_left (integral_mono
    (Real.integrable_cosh_mul_mul_exp_neg_mul_cosh σ hc)
    (Real.integrable_cosh_mul_mul_exp_neg_mul_cosh τ hc) fun t ↦ ?_) one_half_pos.le
  gcongr
  rw [Real.cosh_le_cosh, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg t)

/-- **Decay of the kernel.** `|K_ν(c)| ≤ (π / (2c))^{1/2} e^{(Re ν)² / (2c) − c}`: for `c > 0`,
by `cosh t ≥ 1 + t² / 2`, the full-line form is dominated by a Gaussian integral. -/
theorem norm_positiveAxisBesselK_le_sqrt_mul_exp (ν : ℂ) (c : ℝ) :
    ‖positiveAxisBesselK ν c‖ ≤ √(π / (2 * c)) * Real.exp (ν.re ^ 2 / (2 * c) - c) := by
  rcases le_or_gt c 0 with hc | hc
  · rw [positiveAxisBesselK_of_nonpos ν hc, norm_zero]
    positivity
  refine (norm_positiveAxisBesselK_le ν c).trans ?_
  rw [positiveAxisBesselK_ofReal_eq_integral, ofReal_re]
  set σ := ν.re
  set E := Real.exp (σ ^ 2 / (2 * c) - c)
  have hg : Integrable fun t : ℝ ↦ E * Real.exp (-(c / 2) * (t - σ / c) ^ 2) :=
    ((integrable_exp_neg_mul_sq (half_pos hc)).comp_sub_right (σ / c)).const_mul _
  calc 1 / 2 * ∫ t, Real.exp (σ * t) * Real.exp (-(c * Real.cosh t))
      ≤ 1 / 2 * ∫ t, E * Real.exp (-(c / 2) * (t - σ / c) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (integral_mono
          (Real.integrable_exp_mul_mul_exp_neg_mul_cosh σ hc) hg fun t ↦ ?_) one_half_pos.le
        have h : σ ^ 2 / (2 * c) - c + -(c / 2) * (t - σ / c) ^ 2 =
            σ * t - c * (1 + t ^ 2 / 2) := by
          field_simp
          ring
        rw [← Real.exp_add, ← Real.exp_add, h, Real.exp_le_exp]
        nlinarith [Real.one_add_sq_div_two_le_cosh t]
    _ = √(π / (2 * c)) * E := by
        rw [integral_const_mul,
          integral_sub_right_eq_self (fun t ↦ Real.exp (-(c / 2) * t ^ 2)) (σ / c),
          integral_gaussian, sqrt_pi_div_half]
        ring

/-- **Decay of the kernel for `x ≥ 1`.**
`|K_ν(x)| ≤ (π / 2)^{1/2} e^{(Re ν)² / 2} x^{−1/2} e^{−x}`. -/
theorem norm_positiveAxisBesselK_le_rpow_mul_exp (ν : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖positiveAxisBesselK ν x‖ ≤
      √(π / 2) * Real.exp (ν.re ^ 2 / 2) * x ^ (-(1 / 2) : ℝ) * Real.exp (-x) := by
  have hx0 : 0 < x := one_pos.trans_le hx
  have hsqrt : √(π / (2 * x)) = √(π / 2) * x ^ (-(1 / 2) : ℝ) := by
    rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, ← Real.sqrt_div' _ hx0.le,
      div_div]
  have hexp : Real.exp (ν.re ^ 2 / (2 * x)) ≤ Real.exp (ν.re ^ 2 / 2) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (sq_nonneg _) two_pos (by linarith))
  calc ‖positiveAxisBesselK ν x‖ ≤ √(π / (2 * x)) * Real.exp (ν.re ^ 2 / (2 * x) - x) :=
        norm_positiveAxisBesselK_le_sqrt_mul_exp ν x
    _ = √(π / 2) * Real.exp (ν.re ^ 2 / (2 * x)) * x ^ (-(1 / 2) : ℝ) * Real.exp (-x) := by
        rw [hsqrt, sub_eq_add_neg, Real.exp_add]
        ring
    _ ≤ _ := by gcongr

/-- **Uniform decay of the kernel.** For `ν` in a set with bounded real parts, such as a
vertical strip, there is `C` with `|K_ν(x)| ≤ C x^{−1/2} e^{−x}` for all `x ≥ 1`. -/
theorem exists_norm_positiveAxisBesselK_le {s : Set ℂ} (hs : Bornology.IsBounded (re '' s)) :
    ∃ C, ∀ ν ∈ s, ∀ x : ℝ, 1 ≤ x →
      ‖positiveAxisBesselK ν x‖ ≤ C * x ^ (-(1 / 2) : ℝ) * Real.exp (-x) := by
  obtain ⟨R, hR⟩ := hs.exists_norm_le
  refine ⟨√(π / 2) * Real.exp (R ^ 2 / 2), fun ν hν x hx ↦
    (norm_positiveAxisBesselK_le_rpow_mul_exp ν hx).trans ?_⟩
  have h : ν.re ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hR _ (mem_image_of_mem re hν)) 2
  gcongr

/-- `∫_ℝ cosh(t / 2) e^{−c cosh t} dt = 2 (π / (2c))^{1/2} e^{−c}`, by the substitution
`s = 2 sinh(t / 2)`, under which `cosh t = 1 + s² / 2`. -/
private lemma integral_cosh_half_mul_exp_neg_mul_cosh (c : ℝ) :
    ∫ t : ℝ, Real.cosh (t / 2) * Real.exp (-(c * Real.cosh t)) =
      2 * √(π / (2 * c)) * Real.exp (-c) := by
  set f : ℝ → ℝ := fun t ↦ 2 * Real.sinh (t / 2)
  have hf (t : ℝ) : HasDerivAt f (Real.cosh (t / 2)) t :=
    ((((hasDerivAt_id' t).div_const 2).sinh).const_mul 2).congr_deriv (by ring)
  have hinj : Function.Injective f := fun t u h ↦ by
    have h' : t / 2 = u / 2 := Real.sinh_injective (by simpa [f] using h)
    linarith
  have hrange : f '' univ = univ := by
    rw [image_univ, range_eq_univ]
    intro s
    refine ⟨2 * Real.arsinh (s / 2), ?_⟩
    simp only [f]
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]
    ring
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ ↦ (hf t).hasDerivWithinAt) hinj.injOn
    (fun s : ℝ ↦ Real.exp (-c) * Real.exp (-(c / 2) * s ^ 2))
  rw [hrange, Measure.restrict_univ, integral_const_mul, integral_gaussian,
    sqrt_pi_div_half] at h
  rw [show 2 * √(π / (2 * c)) * Real.exp (-c) = Real.exp (-c) * (2 * √(π / (2 * c))) by ring, h]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [f, smul_eq_mul, abs_of_pos (Real.cosh_pos _)]
  rw [← Real.exp_add, Real.cosh_eq_one_add_two_mul_sinh_half_sq t]
  ring_nf

/-- **The half-integer order** (DLMF 10.39.2): `K_{1/2}(c) = (π / (2c))^{1/2} e^{−c}`. -/
theorem positiveAxisBesselK_one_half (c : ℝ) :
    positiveAxisBesselK (1 / 2) c = ((√(π / (2 * c)) * Real.exp (-c) : ℝ) : ℂ) := by
  rcases le_or_gt c 0 with hc | hc
  · rw [positiveAxisBesselK_of_nonpos _ hc,
      Real.sqrt_eq_zero'.mpr (div_nonpos_of_nonneg_of_nonpos pi_pos.le (by linarith)), zero_mul,
      ofReal_zero]
  -- the even form at `σ = 1/2`, with `cosh (1/2 · t) = cosh (t / 2)`
  have hint : ∫ t : ℝ, Real.cosh (1 / 2 * t) * Real.exp (-(c * Real.cosh t)) =
      2 * √(π / (2 * c)) * Real.exp (-c) := by
    simpa only [one_div, inv_mul_eq_div] using integral_cosh_half_mul_exp_neg_mul_cosh c
  have h := re_positiveAxisBesselK_ofReal_eq_integral_cosh (1 / 2) hc
  rw [hint] at h
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  apply Complex.ext
  · rw [h, ofReal_re]
    ring
  · rw [im_positiveAxisBesselK_ofReal, ofReal_im]

/-- **The bound by the half-integer order.** For a real order with `|σ| ≤ 1/2`,
`K_σ(c) ≤ K_{1/2}(c) = (π / (2c))^{1/2} e^{−c}`. -/
theorem re_positiveAxisBesselK_ofReal_le_sqrt_mul_exp {σ : ℝ} (hσ : |σ| ≤ 1 / 2) (c : ℝ) :
    (positiveAxisBesselK σ c).re ≤ √(π / (2 * c)) * Real.exp (-c) := by
  have h := re_positiveAxisBesselK_ofReal_le_of_abs_le (τ := 1 / 2)
    (hσ.trans_eq (abs_of_pos one_half_pos).symm) c
  rwa [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num, positiveAxisBesselK_one_half, ofReal_re] at h

/-! ### Holomorphy in the order -/

private lemma continuousOn_logPowKernel (j : ℕ) (c : ℝ) :
    ContinuousOn (logPowKernel j c) (Ioi 0) := by
  unfold logPowKernel
  fun_prop (disch := exact fun u hu ↦ ne_of_gt hu)

/-- `(log u)^j e^{−(c / 2)(u + u⁻¹)} = O(u^{−a})` as `u → ∞`, for every `a`. -/
private lemma isBigO_logPowKernel_atTop (j : ℕ) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    logPowKernel j c =O[atTop] (· ^ (-a)) := by
  -- for `u ≥ 1` the kernel is at most `u^j e^{−(c / 2) u}`, which is `O(u^{−a})`
  have hb : (fun u : ℝ ↦ u ^ j * Real.exp (-(c / 2) * u)) =O[atTop] (· ^ (-a)) := by
    refine ((isBigO_refl (fun u : ℝ ↦ u ^ j) atTop).mul
      (isLittleO_exp_neg_mul_rpow_atTop (half_pos hc) (-a - j)).isBigO).congr' ?_ ?_
    · exact EventuallyEq.rfl
    · filter_upwards [eventually_gt_atTop 0] with u hu
      rw [← Real.rpow_natCast, ← Real.rpow_add hu]
      ring_nf
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) hb
  filter_upwards [eventually_ge_atTop 1] with u hu
  have hu0 : 0 < u := one_pos.trans_le hu
  have hlog : |Real.log u| ≤ u := by
    rw [abs_of_nonneg (Real.log_nonneg hu)]
    exact Real.log_le_self hu0.le
  rw [one_mul, logPowKernel, norm_smul, norm_pow, Real.norm_eq_abs, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity)]
  gcongr
  nlinarith [inv_pos.mpr hu0]

/-- `(log u)^j e^{−(c / 2)(u + u⁻¹)} = O(u^{−b})` as `u → 0⁺`, for every `b`: the kernel is
invariant under `u ↦ u⁻¹` up to the sign `(−1)^j`. -/
private lemma isBigO_logPowKernel_nhdsGT (j : ℕ) {c : ℝ} (hc : 0 < c) (b : ℝ) :
    logPowKernel j c =O[𝓝[>] 0] (· ^ (-b)) := by
  have h := (isBigO_logPowKernel_atTop j hc (-b)).comp_tendsto tendsto_inv_nhdsGT_zero
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun u ↦ ?_)).trans (h.congr' EventuallyEq.rfl ?_)
  · simp only [Function.comp_apply, logPowKernel, Real.log_inv, inv_inv, norm_smul, norm_pow,
      Real.norm_eq_abs, abs_neg, add_comm u⁻¹, one_mul, le_refl]
  · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [Function.comp_apply, Real.inv_rpow hu.le, Real.rpow_neg hu.le, inv_inv]

/-- The Mellin transform of `logPowKernel j c` has derivative the Mellin transform of
`logPowKernel (j + 1) c`, at every `ν`. -/
private lemma hasDerivAt_mellin_logPowKernel (j : ℕ) (c : ℝ) (ν : ℂ) :
    HasDerivAt (mellin (logPowKernel j c)) (mellin (logPowKernel (j + 1) c) ν) ν := by
  rcases le_or_gt c 0 with hc | hc
  · rw [show mellin (logPowKernel j c) = fun _ ↦ 0 from funext (mellin_logPowKernel_of_nonpos j hc),
      mellin_logPowKernel_of_nonpos (j + 1) hc]
    exact hasDerivAt_const ν 0
  have h := (mellin_hasDerivAt_of_isBigO_rpow
    ((continuousOn_logPowKernel j c).locallyIntegrableOn measurableSet_Ioi)
    (isBigO_logPowKernel_atTop j hc (ν.re + 1)) (lt_add_one _)
    (isBigO_logPowKernel_nhdsGT j hc (ν.re - 1)) (sub_one_lt _)).2
  have hlog : (fun u : ℝ ↦ Real.log u • logPowKernel j c u) = logPowKernel (j + 1) c := by
    ext u
    rw [logPowKernel, logPowKernel, smul_smul, pow_succ']
  rwa [hlog] at h

/-- The `j`-th derivative of `ν ↦ K_ν(c)` is half the Mellin transform of `logPowKernel j c`. -/
private lemma iteratedDeriv_positiveAxisBesselK_eq_mellin (j : ℕ) (c : ℝ) :
    iteratedDeriv j (fun ν ↦ positiveAxisBesselK ν c) =
      fun ν ↦ 1 / 2 * mellin (logPowKernel j c) ν := by
  induction j with
  | zero =>
    ext ν
    rw [iteratedDeriv_zero, positiveAxisBesselK_eq_mellin, logPowKernel_zero]
  | succ j ih =>
    ext ν
    rw [iteratedDeriv_succ, ih]
    exact ((hasDerivAt_mellin_logPowKernel j c ν).const_mul (1 / 2)).deriv

/-- **Holomorphy in the order.** `ν ↦ K_ν(c)` is entire. -/
theorem differentiable_positiveAxisBesselK (c : ℝ) :
    Differentiable ℂ fun ν ↦ positiveAxisBesselK ν c := by
  have h := iteratedDeriv_positiveAxisBesselK_eq_mellin 0 c
  rw [iteratedDeriv_zero] at h
  rw [h]
  exact fun ν ↦ ((hasDerivAt_mellin_logPowKernel 0 c ν).const_mul (1 / 2)).differentiableAt

/-- **The derivative in the order.**
`∂_ν K_ν(c) = ½ ∫₀^∞ log u exp(−c (u + u⁻¹) / 2) exp(ν log u) du / u`. -/
theorem hasDerivAt_positiveAxisBesselK (ν : ℂ) (c : ℝ) :
    HasDerivAt (fun ν ↦ positiveAxisBesselK ν c) (1 / 2 * ∫ u : ℝ in Ioi 0, (Real.log u : ℂ) *
      (cexp (-(c : ℂ) * ((u : ℂ) + (u : ℂ)⁻¹) / 2) * cexp (ν * (Real.log u : ℂ)) / (u : ℂ))) ν := by
  have h := iteratedDeriv_positiveAxisBesselK_eq_mellin 0 c
  rw [iteratedDeriv_zero] at h
  rw [h]
  simpa only [mellin_logPowKernel, zero_add, pow_one] using
    (hasDerivAt_mellin_logPowKernel 0 c ν).const_mul (1 / 2 : ℂ)

/-- **The derivatives in the order.** For every `j`, the `j`-th derivative of `ν ↦ K_ν(c)` is
`½ ∫₀^∞ (log u)^j exp(−c (u + u⁻¹) / 2) exp(ν log u) du / u`. -/
theorem iteratedDeriv_positiveAxisBesselK (j : ℕ) (ν : ℂ) (c : ℝ) :
    iteratedDeriv j (fun ν ↦ positiveAxisBesselK ν c) ν =
      1 / 2 * ∫ u : ℝ in Ioi 0, (Real.log u : ℂ) ^ j *
        (cexp (-(c : ℂ) * ((u : ℂ) + (u : ℂ)⁻¹) / 2) * cexp (ν * (Real.log u : ℂ)) / (u : ℂ)) := by
  rw [iteratedDeriv_positiveAxisBesselK_eq_mellin j c]
  exact congrArg (1 / 2 * ·) (mellin_logPowKernel j ν c)

local notation "besselKKernel" =>
  (fun (ν : ℂ) (c t : ℝ) ↦ cexp (ν * t) * cexp (-((c : ℂ) * Real.cosh t)))

/-- Away from zero, the derivative of `positiveAxisBesselK ν` in the real argument is minus
the average of the two adjacent orders (DLMF 10.29.2 on the positive axis). -/
theorem hasDerivAt_positiveAxisBesselK_arg (ν : ℂ) {c : ℝ} (hc : c ≠ 0) :
    HasDerivAt (positiveAxisBesselK ν)
      (-(positiveAxisBesselK (ν + 1) c + positiveAxisBesselK (ν - 1) c) / 2) c := by
  rcases hc.lt_or_gt with hc | hc
  · have he : positiveAxisBesselK ν =ᶠ[𝓝 c] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hc] with x hx
      exact positiveAxisBesselK_of_nonpos ν (mem_Iio.mp hx).le
    simpa only [positiveAxisBesselK_of_nonpos _ hc.le, add_zero, neg_zero, zero_div] using
      (hasDerivAt_const c (0 : ℂ)).congr_of_eventuallyEq he
  let δ := c / 2
  have hδ : 0 < δ := half_pos hc
  have hi (p : ℂ) {x : ℝ} (hx : 0 < x) : Integrable (besselKKernel p x) :=
    integrable_exp_mul_mul_exp_neg_mul_cosh (by simpa only [ofReal_re] using hx) p
  let S (x t : ℝ) := besselKKernel (ν + 1) x t + besselKKernel (ν - 1) x t
  have hb (p : ℂ) (t : ℝ) {x : ℝ} (hx : δ ≤ x) :
      ‖besselKKernel p x t‖ ≤ ‖besselKKernel p δ t‖ := by
    simp only [norm_mul, norm_exp, ← ofReal_mul, ← ofReal_neg, ofReal_re]
    gcongr
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := besselKKernel ν) (F' := fun x t ↦ (-1 / 2 : ℂ) * S x t)
    (Ioi_mem_nhds (half_lt_self hc))
    (Eventually.of_forall fun x ↦ (by fun_prop :
      Continuous (fun t ↦ besselKKernel ν x t)).aestronglyMeasurable) (hi ν hc)
    (by dsimp only [S]; fun_prop)
    (bound := fun t ↦ ‖(-1 / 2 : ℂ)‖ *
      (‖besselKKernel (ν + 1) δ t‖ + ‖besselKKernel (ν - 1) δ t‖))
    ?_ (((hi _ hδ).norm.add (hi _ hδ).norm).const_mul _) ?_
  · have he : positiveAxisBesselK ν =
        fun x ↦ (1 / 2 : ℂ) * ∫ t : ℝ, besselKKernel ν x t :=
      funext (positiveAxisBesselK_eq_integral ν)
    rw [he]
    refine (h.2.const_mul (1 / 2 : ℂ)).congr_deriv ?_
    rw [integral_const_mul, integral_add (hi (ν + 1) hc) (hi (ν - 1) hc)]
    simp only [positiveAxisBesselK_eq_integral]
    ring
  · refine Eventually.of_forall fun t x hx ↦ ?_
    rw [norm_mul]
    gcongr
    exact (norm_add_le _ _).trans (add_le_add (hb _ _ hx.le) (hb _ _ hx.le))
  · refine Eventually.of_forall fun t x _ ↦ ?_
    have hd := (((hasDerivAt_id x).ofReal_comp.mul_const (Real.cosh t : ℂ)).neg.cexp).const_mul
      (cexp (ν * t))
    refine hd.congr_deriv ?_
    simp only [S, id_eq, ofReal_one, Pi.neg_apply, ofReal_cosh, Complex.cosh,
      add_mul, sub_mul, one_mul, exp_add, exp_sub, exp_neg]
    ring

/-- The derivative `K_ν′` of `positiveAxisBesselK ν` in the real argument has derivative
`−(K_{ν+1}′(c) + K_{ν−1}′(c))/2` at every `c ≠ 0` (differentiating DLMF 10.29.2). -/
theorem hasDerivAt_deriv_positiveAxisBesselK (ν : ℂ) {c : ℝ} (hc : c ≠ 0) :
    HasDerivAt (deriv (positiveAxisBesselK ν))
      (-(deriv (positiveAxisBesselK (ν + 1)) c + deriv (positiveAxisBesselK (ν - 1)) c) / 2) c := by
  have he : deriv (positiveAxisBesselK ν) =ᶠ[𝓝 c] fun x ↦
      -(positiveAxisBesselK (ν + 1) x + positiveAxisBesselK (ν - 1) x) / 2 := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (mem_compl_singleton_iff.mpr hc)] with x hx
    exact (hasDerivAt_positiveAxisBesselK_arg ν (mem_compl_singleton_iff.mp hx)).deriv
  rw [(hasDerivAt_positiveAxisBesselK_arg (ν + 1) hc).deriv,
    (hasDerivAt_positiveAxisBesselK_arg (ν - 1) hc).deriv]
  exact (((hasDerivAt_positiveAxisBesselK_arg (ν + 1) hc).add
    (hasDerivAt_positiveAxisBesselK_arg (ν - 1) hc)).neg.div_const 2).congr_of_eventuallyEq he

/-- **Exponential decay of the kernel and its derivative.** There is `C ≥ 0` with
`|K_ν(x)| ≤ C e^{−x}` and `|K_ν′(x)| ≤ C e^{−x}` for all `x ≥ 1`. -/
theorem exists_norm_positiveAxisBesselK_and_norm_deriv_le_exp (ν : ℂ) :
    ∃ C, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → ‖positiveAxisBesselK ν x‖ ≤ C * Real.exp (-x) ∧
      ‖deriv (positiveAxisBesselK ν) x‖ ≤ C * Real.exp (-x) := by
  have hs : Bornology.IsBounded (re '' {ν - 1, ν, ν + 1}) :=
    ((toFinite _).image _).isBounded
  obtain ⟨C, hC⟩ := exists_norm_positiveAxisBesselK_le hs
  have hb (μ : ℂ) (hμ : μ ∈ ({ν - 1, ν, ν + 1} : Set ℂ)) (x : ℝ) (hx : 1 ≤ x) :
      ‖positiveAxisBesselK μ x‖ ≤ max C 0 * Real.exp (-x) := by
    refine (hC μ hμ x hx).trans ?_
    have hr : x ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    calc C * x ^ (-(1 / 2) : ℝ) * Real.exp (-x)
        ≤ max C 0 * x ^ (-(1 / 2) : ℝ) * Real.exp (-x) := by gcongr; exact le_max_left _ _
      _ ≤ max C 0 * 1 * Real.exp (-x) := by gcongr
      _ = max C 0 * Real.exp (-x) := by rw [mul_one]
  refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ⟨hb ν (by simp) x hx, ?_⟩⟩
  rw [(hasDerivAt_positiveAxisBesselK_arg ν (by linarith : x ≠ 0)).deriv, norm_div, norm_neg,
    RCLike.norm_ofNat]
  have h₁ := hb (ν + 1) (by simp) x hx
  have h₂ := hb (ν - 1) (by simp) x hx
  linarith [norm_add_le (positiveAxisBesselK (ν + 1) x) (positiveAxisBesselK (ν - 1) x)]

/-- The adjacent-order difference for `positiveAxisBesselK` (DLMF 10.29.1), with the
denominator cleared. For `c ≤ 0`, all three terms vanish. -/
theorem positiveAxisBesselK_add_one_sub_sub_one (ν : ℂ) (c : ℝ) :
    (c : ℂ) * (positiveAxisBesselK (ν + 1) c - positiveAxisBesselK (ν - 1) c) =
      2 * ν * positiveAxisBesselK ν c := by
  rcases le_or_gt c 0 with hc | hc
  · simp only [positiveAxisBesselK_of_nonpos _ hc, sub_zero, mul_zero]
  have hi (p : ℂ) : Integrable (besselKKernel p c) :=
    integrable_exp_mul_mul_exp_neg_mul_cosh (by simpa only [ofReal_re] using hc) p
  let D (t : ℝ) := ν * besselKKernel ν c t -
    ((c : ℂ) / 2) * (besselKKernel (ν + 1) c - besselKKernel (ν - 1) c) t
  have hd (t : ℝ) : HasDerivAt (besselKKernel ν c) (D t) t := by
    have h₁ := ((hasDerivAt_id t).ofReal_comp.const_mul ν).cexp
    have h₂ := ((Real.hasDerivAt_cosh t).ofReal_comp.const_mul (c : ℂ)).neg.cexp
    refine (h₁.mul h₂).congr_deriv ?_
    simp only [D, Pi.sub_apply, id_eq, ofReal_one, Pi.neg_apply, ofReal_sinh,
      Complex.sinh, add_mul, sub_mul, one_mul, exp_add, exp_sub, exp_neg]
    ring
  have hdint : Integrable D := (hi ν).const_mul _ |>.sub
    (((hi (ν + 1)).sub (hi (ν - 1))).const_mul _)
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hd hdint (hi ν)
  dsimp only [D] at hz
  rw [integral_sub ((hi ν).const_mul ν)
      (((hi (ν + 1)).sub (hi (ν - 1))).const_mul ((c : ℂ) / 2)),
    integral_const_mul, integral_const_mul, integral_sub' (hi (ν + 1)) (hi (ν - 1))] at hz
  simp only [positiveAxisBesselK_eq_integral]
  linear_combination -hz

/-- The real part of the adjacent-order difference for `positiveAxisBesselK` (DLMF 10.29.1) at a
real order `σ`: `c (Re K_{σ+1}(c) − Re K_{σ−1}(c)) = 2σ Re K_σ(c)`. -/
theorem re_positiveAxisBesselK_add_one_sub_sub_one (σ c : ℝ) :
    c * ((positiveAxisBesselK ((σ : ℂ) + 1) c).re - (positiveAxisBesselK ((σ : ℂ) - 1) c).re) =
      2 * σ * (positiveAxisBesselK σ c).re := by
  have h := congrArg re (positiveAxisBesselK_add_one_sub_sub_one σ c)
  rw [← ofReal_ofNat 2, ← ofReal_mul] at h
  simpa only [re_ofReal_mul, sub_re] using h

/-- Away from zero, the derivative of `x^ν K_ν(x)` is `−x^ν K_{ν−1}(x)` (DLMF 10.29.4 on the
positive axis). For `c < 0` both functions vanish near `c`. -/
theorem hasDerivAt_cpow_mul_positiveAxisBesselK (ν : ℂ) {c : ℝ} (hc : c ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ ν * positiveAxisBesselK ν x)
      (-((c : ℂ) ^ ν * positiveAxisBesselK (ν - 1) c)) c := by
  rcases hc.lt_or_gt with hc | hc
  · rw [positiveAxisBesselK_of_nonpos _ hc.le, mul_zero, neg_zero]
    refine (hasDerivAt_const c (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hc] with x (hx : x < 0)
    rw [positiveAxisBesselK_of_nonpos ν hx.le, mul_zero]
  have hpow : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ ν) (ν * (c : ℂ) ^ (ν - 1)) c := by
    simpa only [id_eq, mul_one] using!
      ((hasDerivAt_id (c : ℂ)).cpow_const (c := ν) (ofReal_mem_slitPlane.2 hc)).comp_ofReal
  refine (hpow.mul (hasDerivAt_positiveAxisBesselK_arg ν hc.ne')).congr_deriv ?_
  -- `2 ν K_ν(c) = c (K_{ν+1}(c) − K_{ν−1}(c))` removes the term `ν c^{ν−1} K_ν(c)`
  have h := positiveAxisBesselK_add_one_sub_sub_one ν c
  linear_combination -(c : ℂ) ^ (ν - 1) / 2 * h + (positiveAxisBesselK (ν + 1) c -
    positiveAxisBesselK (ν - 1) c) / 2 * mul_cpow_sub_one (ofReal_ne_zero.mpr hc.ne') ν

/-- Away from zero, the derivative of `x^σ Re K_σ(x)` at a real order `σ` is `−x^σ Re K_{σ−1}(x)`
(DLMF 10.29.4 on the positive axis). -/
theorem hasDerivAt_rpow_mul_re_positiveAxisBesselK (σ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ x ^ σ * (positiveAxisBesselK σ x).re)
      (-(c ^ σ * (positiveAxisBesselK ((σ : ℂ) - 1) c).re)) c := by
  -- the complex power agrees with the real one where the kernel does not vanish
  have hre (μ : ℂ) (x : ℝ) : ((x : ℂ) ^ (σ : ℂ) * positiveAxisBesselK μ x).re =
      x ^ σ * (positiveAxisBesselK μ x).re := by
    rcases le_or_gt x 0 with hx | hx
    · simp only [positiveAxisBesselK_of_nonpos μ hx, mul_zero, zero_re]
    · rw [← ofReal_cpow hx.le, re_ofReal_mul]
  simpa only [Function.comp_def, reCLM_apply, neg_re, hre] using
    reCLM.hasFDerivAt.comp_hasDerivAt c (hasDerivAt_cpow_mul_positiveAxisBesselK σ hc)

/-- The order-three-halves identity `K_{3/2}(c) = (1 + 1/c) K_{1/2}(c)` (DLMF 10.29.1 at
order `1/2`, with 10.27.3). The identity also holds for the zero extension to nonpositive
arguments. -/
theorem positiveAxisBesselK_three_halves (c : ℝ) :
    positiveAxisBesselK (3 / 2) c = ((1 + 1 / c : ℝ) : ℂ) * positiveAxisBesselK (1 / 2) c := by
  rcases le_or_gt c 0 with hc | hc
  · simp [positiveAxisBesselK_of_nonpos _ hc]
  have h := positiveAxisBesselK_add_one_sub_sub_one (1 / 2) c
  have hsub : (1 / 2 : ℂ) - 1 = -(1 / 2) := by norm_num
  have hadd : (1 / 2 : ℂ) + 1 = 3 / 2 := by norm_num
  rw [hsub, hadd, positiveAxisBesselK_neg] at h
  have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  push_cast
  field_simp
  linear_combination h

/-- The modified Bessel equation (DLMF 10.25.1) for `positiveAxisBesselK` at positive real
arguments and arbitrary complex order. The equation also holds for the zero extension to
nonpositive arguments. -/
theorem positiveAxisBesselK_ode (ν : ℂ) (c : ℝ) :
    (c : ℂ) ^ 2 * deriv^[2] (positiveAxisBesselK ν) c +
      (c : ℂ) * deriv (positiveAxisBesselK ν) c -
      ((c : ℂ) ^ 2 + ν ^ 2) * positiveAxisBesselK ν c = 0 := by
  by_cases hc : c = 0
  · subst c
    simp [positiveAxisBesselK_of_nonpos ν le_rfl]
  rw [Function.iterate_succ_apply', Function.iterate_one,
    (hasDerivAt_deriv_positiveAxisBesselK ν hc).deriv,
    (hasDerivAt_positiveAxisBesselK_arg (ν + 1) hc).deriv,
    (hasDerivAt_positiveAxisBesselK_arg (ν - 1) hc).deriv,
    (hasDerivAt_positiveAxisBesselK_arg ν hc).deriv]
  rw [add_sub_cancel_right, sub_add_cancel]
  have h₁ := positiveAxisBesselK_add_one_sub_sub_one (ν + 1) c
  have h₂ := positiveAxisBesselK_add_one_sub_sub_one (ν - 1) c
  have h₀ := positiveAxisBesselK_add_one_sub_sub_one ν c
  rw [add_sub_cancel_right] at h₁
  rw [sub_add_cancel] at h₂
  linear_combination (c : ℂ) / 4 * (h₁ - h₂) + ν / 2 * h₀

/-! ### The Macdonald form: the Mellin transform and the behaviour at `0` -/

/-- **The Macdonald form** (DLMF 10.32.10): for `c > 0`,
`K_ν(c) = ½ (c / 2)^{−ν} ∫₀^∞ s^{ν − 1} e^{−s − c² / (4s)} ds`. -/
theorem positiveAxisBesselK_eq_cpow_mul_integral (ν : ℂ) {c : ℝ} (hc : 0 < c) :
    positiveAxisBesselK ν c = (c / 2 : ℂ) ^ (-ν) / 2 *
      ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (ν - 1) * Real.exp (-(s + c ^ 2 / 4 / s)) := by
  rw [positiveAxisBesselK_eq_integral_cosh ν hc, integral_exp_neg_mul_cosh_mul_cosh_Ioi hc]

/-- The Macdonald integral (DLMF 10.32.10) for the real part of `K_σ(c)` at real order. -/
theorem re_positiveAxisBesselK_ofReal_eq_integral (σ : ℝ) {c : ℝ} (hc : 0 < c) :
    (positiveAxisBesselK σ c).re = (c / 2) ^ (-σ) / 2 *
      ∫ s in Ioi (0 : ℝ), s ^ (σ - 1) * Real.exp (-(s + c ^ 2 / 4 / s)) := by
  rw [positiveAxisBesselK_eq_cpow_mul_integral _ hc, ← ofReal_re (_ * _ : ℝ)]
  apply congrArg Complex.re
  simp only [ofReal_mul, ofReal_div, ofReal_cpow (show 0 ≤ c / 2 by positivity),
    ofReal_neg, ofReal_ofNat, ← integral_complex_ofReal]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  simp only [ofReal_cpow (mem_Ioi.1 hs).le, ofReal_sub, ofReal_one]

/-- **The behaviour at `0`** (DLMF 10.30.2): for `Re ν > 0`, `K_ν(c) ~ ½ Γ(ν) (c / 2)^{−ν}` as
`c → 0⁺`, in the form `(c / 2)^ν K_ν(c) → Γ(ν) / 2`. -/
theorem tendsto_cpow_mul_positiveAxisBesselK_nhdsGT_zero {ν : ℂ} (hν : 0 < ν.re) :
    Tendsto (fun c : ℝ ↦ (c / 2 : ℂ) ^ ν * positiveAxisBesselK ν c) (𝓝[>] 0)
      (𝓝 (Gamma ν / 2)) := by
  have hsq : Tendsto (fun c : ℝ ↦ c ^ 2 / 4) (𝓝[>] 0) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun c ↦ mem_Ici.mpr (by positivity))
    have hcont : Continuous fun c : ℝ ↦ c ^ 2 / 4 := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine (((tendsto_integral_cpow_mul_exp_neg_add_div_Ioi hν).comp hsq).div_const 2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
  have hc2 : (c / 2 : ℂ) ^ ν ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff, not_and_or]
    exact Or.inl (div_ne_zero (ofReal_ne_zero.mpr hc.ne') two_ne_zero)
  rw [Function.comp_apply, positiveAxisBesselK_eq_cpow_mul_integral ν hc, cpow_neg]
  set I := ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (ν - 1) * Real.exp (-(s + c ^ 2 / 4 / s))
  field_simp

/-- The behaviour at `0` (DLMF 10.30.2) for the real part at a real order `σ > 0`:
`(c / 2)^σ Re K_σ(c) → Γ(σ) / 2` as `c → 0⁺`. -/
theorem tendsto_rpow_mul_re_positiveAxisBesselK_nhdsGT_zero {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun c : ℝ ↦ (c / 2) ^ σ * (positiveAxisBesselK σ c).re) (𝓝[>] 0)
      (𝓝 (Real.Gamma σ / 2)) := by
  have h := (continuous_re.tendsto _).comp
    (tendsto_cpow_mul_positiveAxisBesselK_nhdsGT_zero (ν := σ) (by simpa using hσ))
  rw [Gamma_ofReal, ← ofReal_ofNat, ← ofReal_div, ofReal_re] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
  rw [Function.comp_apply, ← ofReal_div, ← ofReal_cpow (by positivity), re_ofReal_mul]

/-- **The behaviour at `0` of order `0`** (DLMF 10.30.3): `K_0(c) ~ −log c` as `c → 0⁺`. -/
theorem isEquivalent_re_positiveAxisBesselK_zero_neg_log_nhdsGT_zero :
    (fun c : ℝ ↦ (positiveAxisBesselK 0 c).re) ~[𝓝[>] 0] fun c ↦ -Real.log c := by
  -- In the variable `x = 1/c → ∞`, the derivative of `K_0(1/x) − log x` is `(K_1(1/x)/x − 1)/x`.
  have hone : Tendsto (fun x : ℝ ↦ x⁻¹ * (positiveAxisBesselK 1 x⁻¹).re) atTop (𝓝 1) := by
    have h := ((tendsto_rpow_mul_re_positiveAxisBesselK_nhdsGT_zero one_pos).const_mul 2).comp
      tendsto_inv_atTop_nhdsGT_zero
    simp only [Real.Gamma_one, mul_one_div_cancel (two_ne_zero' ℝ)] at h
    refine h.congr fun x ↦ ?_
    rw [Function.comp_apply, Real.rpow_one, ofReal_one, ← mul_assoc, mul_div_cancel₀ _ two_ne_zero]
  have hderiv : ∀ᶠ x : ℝ in atTop, HasDerivAt (fun x ↦ (positiveAxisBesselK 0 x⁻¹).re - Real.log x)
      ((x⁻¹ * (positiveAxisBesselK 1 x⁻¹).re - 1) * x⁻¹) x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hK : HasDerivAt (positiveAxisBesselK 0) (-positiveAxisBesselK 1 x⁻¹) x⁻¹ :=
      (hasDerivAt_positiveAxisBesselK_arg 0 (inv_ne_zero hx.ne')).congr_deriv (by
        rw [zero_add, zero_sub, positiveAxisBesselK_neg, neg_div, add_self_div_two])
    have h := reCLM.hasFDerivAt.comp_hasDerivAt x (hK.scomp x (hasDerivAt_inv hx.ne'))
    refine (h.sub (Real.hasDerivAt_log hx.ne')).congr_deriv ?_
    rw [reCLM_apply, real_smul, re_ofReal_mul, neg_re]
    ring
  have hlog : (fun x : ℝ ↦ (positiveAxisBesselK 0 x⁻¹).re - Real.log x) =o[atTop] Real.log := by
    refine TauCeti.isLittleO_atTop_of_hasDerivAt hderiv
      ((eventually_ne_atTop 0).mono fun x hx ↦ Real.hasDerivAt_log hx)
      ((eventually_ge_atTop 0).mono fun x hx ↦ inv_nonneg.2 hx) Real.tendsto_log_atTop ?_
    have h0 := (hone.sub_const 1)
    rw [sub_self] at h0
    simpa only [one_mul] using ((isLittleO_one_iff ℝ).2 h0).mul_isBigO
      (isBigO_refl (fun x : ℝ ↦ x⁻¹) atTop)
  refine (hlog.comp_tendsto tendsto_inv_nhdsGT_zero).congr (fun c ↦ ?_) fun c ↦ ?_
  · simp only [Function.comp_apply, inv_inv, Real.log_inv, Pi.sub_apply]
  · rw [Function.comp_apply, Real.log_inv]

/-- The logarithmic singularity of `K_0` at `0`, with a rescaled argument. -/
theorem isLittleO_re_positiveAxisBesselK_zero_div_add_log_nhdsGT_zero {θ : ℝ} (hθ : 0 < θ) :
    (fun t : ℝ ↦ (positiveAxisBesselK 0 (t / θ)).re + Real.log t) =o[𝓝[>] 0]
      Real.log := by
  have hlog := TauCeti.Real.isLittleO_const_log_nhdsGT_zero (c := Real.log θ)
  have hdiv : (fun t : ℝ ↦ Real.log (t / θ)) =ᶠ[𝓝[>] 0] fun t ↦ Real.log t - Real.log θ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact Real.log_div ht.ne' hθ.ne'
  have hx : Tendsto (fun t : ℝ ↦ t / θ) (𝓝[>] 0) (𝓝[>] 0) :=
    (TauCeti.tendsto_const_mul_nhdsGT_zero (inv_pos.2 hθ)).congr fun t ↦ inv_mul_eq_div θ t
  have h := ((isLittleO_neg_right.1
    isEquivalent_re_positiveAxisBesselK_zero_neg_log_nhdsGT_zero.isLittleO).comp_tendsto
      hx).trans_isBigO (hdiv.trans_isBigO ((isBigO_refl _ _).sub hlog.isBigO))
  refine (h.add hlog).congr' ?_ EventuallyEq.rfl
  filter_upwards [hdiv] with t ht
  simp only [Function.comp_apply, Pi.sub_apply, ht]
  ring

/-- **The Mellin transform of `K_ν`** (DLMF 10.43.19). For `|Re ν| < Re s`, the Mellin transform
`∫₀^∞ K_ν(y) y^{s − 1} dy` converges absolutely and equals
`2^{s − 2} Γ((s + ν) / 2) Γ((s − ν) / 2)`. -/
theorem hasMellin_positiveAxisBesselK {ν s : ℂ} (hs : |ν.re| < s.re) :
    HasMellin (positiveAxisBesselK ν) s
      (2 ^ (s - 2) * Gamma ((s + ν) / 2) * Gamma ((s - ν) / 2)) := by
  set Q : ℝ → ℂ := fun c ↦ ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (ν - 1) * Real.exp (-(t + c / t))
    with hQdef
  have h₁ : 0 < ((s - ν) / ((2 : ℝ) : ℂ)).re := by
    rw [ofReal_ofNat, div_ofNat_re, sub_re]
    linarith [le_abs_self ν.re]
  have h₂ : 0 < ((s - ν) / ((2 : ℝ) : ℂ) + ν).re := by
    rw [ofReal_ofNat, add_re, div_ofNat_re, sub_re]
    linarith [neg_abs_le ν.re]
  -- `K_ν(y) = ½ (y / 2)^{−ν} Q((y / 2)²)`: substitute `t²` into `Q`, weight by `t^{−ν}`,
  -- then rescale `t = y / 2`
  set m := Gamma ((s - ν) / ((2 : ℝ) : ℂ)) * Gamma ((s - ν) / ((2 : ℝ) : ℂ) + ν) with hm
  have hQ₂ : HasMellin (fun t : ℝ ↦ Q (t ^ (2 : ℝ))) (s - ν) (|(2 : ℝ)|⁻¹ • m) :=
    (hasMellin_integral_cpow_mul_exp_neg_add_div_Ioi h₁ h₂).comp_rpow two_ne_zero
  have hQ : HasMellin (fun t : ℝ ↦ (t : ℂ) ^ (-ν) • Q (t ^ (2 : ℝ))) s (|(2 : ℝ)|⁻¹ • m) :=
    HasMellin.cpow_smul (by rwa [← sub_eq_add_neg])
  have hhalf : (0 : ℝ) < 1 / 2 := one_half_pos
  have hscale : HasMellin (fun y : ℝ ↦ (1 / 2 : ℂ) •
      (((1 / 2 * y : ℝ) : ℂ) ^ (-ν) • Q ((1 / 2 * y) ^ (2 : ℝ)))) s
      ((1 / 2 : ℂ) • (((1 / 2 : ℝ) : ℂ) ^ (-s) • (|(2 : ℝ)|⁻¹ • m))) :=
    ⟨((MellinConvergent.comp_mul_left hhalf).mpr hQ.1).const_smul _, by
      rw [mellin_const_smul, mellin_comp_mul_left (fun t : ℝ ↦ (t : ℂ) ^ (-ν) • Q (t ^ (2 : ℝ))) s
        hhalf, hQ.2]⟩
  have hval : (1 / 2 : ℂ) • (((1 / 2 : ℝ) : ℂ) ^ (-s) • (|(2 : ℝ)|⁻¹ • m)) =
      2 ^ (s - 2) * Gamma ((s + ν) / 2) * Gamma ((s - ν) / 2) := by
    have harg : (2 : ℂ).arg ≠ π := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, arg_ofReal_of_nonneg zero_le_two]
      exact pi_pos.ne
    have hpow : ((1 / 2 : ℝ) : ℂ) ^ (-s) = 2 ^ s := by
      rw [show ((1 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ by norm_num, inv_cpow _ _ harg, cpow_neg, inv_inv]
    have hsub : (2 : ℂ) ^ (s - 2) = 2 ^ s / 4 := by
      rw [cpow_sub _ _ two_ne_zero, cpow_two]
      norm_num
    have hadd : (s - ν) / ((2 : ℝ) : ℂ) + ν = (s + ν) / 2 := by
      push_cast
      ring
    rw [hm, hadd, hpow, hsub, abs_two, real_smul, smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  rw [← hval]
  refine (TauCeti.hasMellin_congr fun y (hy : 0 < y) ↦ ?_).mpr hscale
  have hy2 : (1 / 2 * y) ^ (2 : ℝ) = y ^ 2 / 4 := by
    rw [Real.rpow_two]
    ring
  rw [positiveAxisBesselK_eq_cpow_mul_integral ν hy]
  simp only [hQdef, hy2, smul_eq_mul]
  push_cast
  rw [show 1 / 2 * (y : ℂ) = y / 2 by ring]
  ring

end Complex
