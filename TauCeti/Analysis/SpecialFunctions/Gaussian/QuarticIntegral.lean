/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.Exp.Taylor
import TauCeti.Analysis.SpecialFunctions.Gaussian.Moments
import TauCeti.Analysis.SpecialFunctions.Hermite.FourierIntegral

/-!
# The zero-dimensional quartic integral and its perturbation series

The quartic integral `Z(j, g) = ∫ exp(-φ² / 2 - g φ⁴ / 24 + j φ) dφ` over `ℝ`
(`TauCeti.quarticIntegral`) is the partition function of the `φ⁴` interaction in zero spacetime
dimensions, with source `j` and coupling `g`. It is the standard model in which perturbation
theory can be checked against an exact answer.

The integrand is integrable exactly when `0 ≤ re g` (`TauCeti.integrable_cexp_quartic_iff`),
whatever `j`, and at `g = 0` the integral is the Gaussian `√(2π) exp(j² / 2)`
(`TauCeti.quarticIntegral_zero_right`). Expanding `exp(-g φ⁴ / 24)` and integrating term by term
against the Gaussian gives the perturbative coefficients
`aₙ(j) = (-1)ⁿ / (24ⁿ n!) ∫ φ⁴ⁿ exp(-φ² / 2 + j φ) dφ` (`TauCeti.quarticCoefficient`). The main
result, `TauCeti.norm_quarticIntegral_sub_sum_le`, is that on the closed half-plane `0 ≤ re g`
the partial sums of `∑ aₙ(j) gⁿ` approximate `Z(j, g)` with the explicit remainder
`|g|^N / (24^N N!) ∫ φ^(4N) exp(-φ² / 2 + re(j) φ) dφ`. Since `re(g φ⁴ / 24) ≥ 0`, this follows
pointwise from `|e^(-x) - ∑_{n < N} (-x)ⁿ / n!| ≤ |x|^N / N!` for `0 ≤ re x`
(`Complex.norm_exp_sub_sum_range_le_of_re_nonpos`).

At `j = 0` the coefficients are `aₙ(0) = (-1)ⁿ √(2π) (4n - 1)‼ / (24ⁿ n!)`
(`TauCeti.quarticCoefficient_zero_right`), so the remainder after `N` terms is at most
`√(2π) (4N - 1)‼ / (24^N N!) |g|^N` (`TauCeti.norm_quarticIntegral_zero_sub_sum_le`). The ratio
of consecutive coefficients is `(4n + 1)(4n + 3) / (24(n + 1))`, which tends to infinity, so the
series `∑ aₙ(0) gⁿ` diverges for every `g ≠ 0`
(`TauCeti.not_summable_quarticCoefficient_zero_mul_pow`): the perturbation series is asymptotic
and has radius of convergence zero.

## References

* R. E. Borcherds and A. Barnard, *Lectures on quantum field theory*, arXiv:math-ph/0204014,
  §5 (pp. 25–27).
-/

public section

noncomputable section

open MeasureTheory Complex Filter Finset
open scoped Nat

namespace TauCeti

/-- The zero-dimensional quartic integral `Z(j, g) = ∫ exp(-φ² / 2 - g φ⁴ / 24 + j φ) dφ` with
source `j` and coupling `g`. It converges absolutely exactly when `0 ≤ re g`
(`TauCeti.integrable_cexp_quartic_iff`), and is `0` by convention otherwise. -/
def quarticIntegral (j g : ℂ) : ℂ :=
  ∫ t : ℝ, cexp (-(t : ℂ) ^ 2 / 2 - g * (t : ℂ) ^ 4 / 24 + j * t)

/-- The coefficient `aₙ(j) = (-1)ⁿ / (24ⁿ n!) ∫ φ⁴ⁿ exp(-φ² / 2 + j φ) dφ` of `gⁿ` in the
perturbation series of the quartic integral `TauCeti.quarticIntegral`. -/
def quarticCoefficient (n : ℕ) (j : ℂ) : ℂ :=
  (-1) ^ n / (24 ^ n * (n ! : ℂ)) *
    ∫ t : ℝ, (t : ℂ) ^ (4 * n) * cexp (-(t : ℂ) ^ 2 / 2 + j * t)

theorem quarticIntegral_def (j g : ℂ) :
    quarticIntegral j g = ∫ t : ℝ, cexp (-(t : ℂ) ^ 2 / 2 - g * (t : ℂ) ^ 4 / 24 + j * t) :=
  (rfl)

theorem quarticCoefficient_def (n : ℕ) (j : ℂ) :
    quarticCoefficient n j = (-1) ^ n / (24 ^ n * (n ! : ℂ)) *
      ∫ t : ℝ, (t : ℂ) ^ (4 * n) * cexp (-(t : ℂ) ^ 2 / 2 + j * t) :=
  (rfl)

/-- The real part of the Gaussian exponent with a complex linear term. -/
private theorem re_neg_sq_div_two_add_mul (j : ℂ) (t : ℝ) :
    (-(t : ℂ) ^ 2 / 2 + j * t).re = -t ^ 2 / 2 + j.re * t := by
  rw [show (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) by push_cast; rfl]
  simp only [add_re, neg_re, div_ofNat_re, re_mul_ofReal, ofReal_re]

/-- The real part of the quartic exponent. -/
private theorem re_quartic_exponent (j g : ℂ) (t : ℝ) :
    (-(t : ℂ) ^ 2 / 2 - g * (t : ℂ) ^ 4 / 24 + j * t).re =
      -t ^ 2 / 2 - g.re * t ^ 4 / 24 + j.re * t := by
  rw [show (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    show (t : ℂ) ^ 4 = ((t ^ 4 : ℝ) : ℂ) by push_cast; rfl]
  simp only [add_re, sub_re, neg_re, div_ofNat_re, mul_re, ofReal_re, ofReal_im, mul_zero,
    sub_zero]

/-- The Gaussian `exp(-φ² / 2 + j φ)` with a complex linear term, times a monomial, is integrable;
this is `TauCeti.integrable_pow_mul_cexp_neg_sq_div_two_sub_I_mul` at the frequency `I * j`. -/
private theorem integrable_pow_mul_cexp_neg_sq_div_two_add_mul (k : ℕ) (j : ℂ) :
    Integrable fun t : ℝ ↦ (t : ℂ) ^ k * cexp (-(t : ℂ) ^ 2 / 2 + j * t) := by
  refine (integrable_pow_mul_cexp_neg_sq_div_two_sub_I_mul k (I * j)).congr
    (ae_of_all _ fun t ↦ ?_)
  simp only
  congr 2
  linear_combination (-(j * t)) * I_sq

/-- The quartic integrand is integrable for every source `j` when `0 ≤ re g`. -/
theorem integrable_cexp_quartic {g : ℂ} (hg : 0 ≤ g.re) (j : ℂ) :
    Integrable fun t : ℝ ↦ cexp (-(t : ℂ) ^ 2 / 2 - g * (t : ℂ) ^ 4 / 24 + j * t) := by
  refine (integrable_pow_mul_cexp_neg_sq_div_two_add_mul 0 j).mono (by fun_prop)
    (ae_of_all _ fun t ↦ ?_)
  rw [pow_zero, one_mul, norm_exp, norm_exp, re_neg_sq_div_two_add_mul, re_quartic_exponent,
    Real.exp_le_exp]
  have : 0 ≤ g.re * t ^ 4 := mul_nonneg hg (by positivity)
  linarith

/-- The quartic integrand is integrable exactly when `0 ≤ re g`, whatever the source `j`: for
`re g < 0` its modulus `exp(-φ² / 2 - re(g) φ⁴ / 24 + re(j) φ)` tends to infinity. -/
theorem integrable_cexp_quartic_iff {g j : ℂ} :
    (Integrable fun t : ℝ ↦ cexp (-(t : ℂ) ^ 2 / 2 - g * (t : ℂ) ^ 4 / 24 + j * t)) ↔
      0 ≤ g.re := by
  refine ⟨fun h ↦ ?_, fun hg ↦ integrable_cexp_quartic hg j⟩
  by_contra! hg
  set c := -g.re / 24 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  set R := max 1 ((1 / 2 + |j.re|) / c)
  -- on `[R, ∞)` the exponent `-φ² / 2 + c φ⁴ + re(j) φ` is nonnegative
  have hsub : Set.Ici R ⊆
      {t : ℝ | 1 ≤ ‖cexp (-(t : ℂ) ^ 2 / 2 - g * (t : ℂ) ^ 4 / 24 + j * t)‖} := by
    intro t ht
    have h1 : 1 ≤ t := (le_max_left _ _).trans ht
    have h2 : 1 / 2 + |j.re| ≤ c * t := by
      rw [← div_le_iff₀' hc0]
      exact (le_max_right _ _).trans ht
    have hre : (-(t : ℂ) ^ 2 / 2 - g * (t : ℂ) ^ 4 / 24 + j * t).re =
        -t ^ 2 / 2 + c * t ^ 4 + j.re * t := by
      rw [re_quartic_exponent, hc]
      ring
    simp only [Set.mem_ofPred_eq, norm_exp, hre, Real.one_le_exp_iff]
    have h3 : t ^ 2 ≤ t ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
    have h4 : t ≤ t ^ 3 := le_self_pow₀ h1 (by norm_num)
    have h5 : (1 / 2 + |j.re|) * t ^ 3 ≤ c * t ^ 4 := by
      calc (1 / 2 + |j.re|) * t ^ 3 ≤ c * t * t ^ 3 := by gcongr
        _ = c * t ^ 4 := by ring
    nlinarith [neg_abs_le j.re, abs_nonneg j.re]
  have hfin := (measure_mono hsub).trans_lt (h.measure_norm_ge_lt_top one_pos)
  simp at hfin

/-- At zero coupling the quartic integral is the Gaussian integral `√(2π) exp(j² / 2)`. -/
@[simp]
theorem quarticIntegral_zero_right (j : ℂ) :
    quarticIntegral j 0 = Real.sqrt (2 * Real.pi) * cexp (j ^ 2 / 2) := by
  have h := integral_cexp_quadratic (b := -1 / 2) (by norm_num) j 0
  have hint : (fun t : ℝ ↦ cexp (-(t : ℂ) ^ 2 / 2 - 0 * (t : ℂ) ^ 4 / 24 + j * t)) =
      fun t : ℝ ↦ cexp (-1 / 2 * (t : ℂ) ^ 2 + j * t + 0) := by
    ext t
    ring_nf
  rw [quarticIntegral_def, hint, h]
  have hπ : (Real.pi : ℂ) / -(-1 / 2) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [hπ, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
  congr 2
  ring

/-- The `n`-th term `aₙ(j) gⁿ` of the perturbation series is the integral of the `n`-th term of
the exponential series of `exp(-g φ⁴ / 24)` against `exp(-φ² / 2 + j φ)`. -/
private theorem quarticCoefficient_mul_pow (n : ℕ) (j g : ℂ) :
    quarticCoefficient n j * g ^ n = ∫ t : ℝ, (-(g * (t : ℂ) ^ 4 / 24)) ^ n / (n ! : ℂ) *
      cexp (-(t : ℂ) ^ 2 / 2 + j * t) := by
  rw [quarticCoefficient_def, mul_comm, ← mul_assoc, ← integral_const_mul]
  congr 1
  ext t
  rw [pow_mul, show -(g * (t : ℂ) ^ 4 / 24) = -1 / 24 * g * (t : ℂ) ^ 4 by ring, mul_pow, mul_pow,
    div_pow]
  ring

/-- The pointwise remainder bound behind `TauCeti.norm_quarticIntegral_sub_sum_le`: for
`0 ≤ re g` the Taylor remainder of `exp(-g φ⁴ / 24)` after `N` terms, times `exp(-φ² / 2 + j φ)`,
is at most `|g|^N / (24^N N!) φ^(4N) exp(-φ² / 2 + re(j) φ)`. -/
private theorem norm_exp_sub_sum_mul_cexp_le {g : ℂ} (hg : 0 ≤ g.re) (j : ℂ) (N : ℕ) (t : ℝ) :
    ‖(cexp (-(g * (t : ℂ) ^ 4 / 24)) -
        ∑ n ∈ range N, (-(g * (t : ℂ) ^ 4 / 24)) ^ n / (n ! : ℂ)) *
        cexp (-(t : ℂ) ^ 2 / 2 + j * t)‖ ≤
      ‖g‖ ^ N / (24 ^ N * (N ! : ℝ)) * (t ^ (4 * N) * Real.exp (-t ^ 2 / 2 + j.re * t)) := by
  have hre : (-(g * (t : ℂ) ^ 4 / 24)).re ≤ 0 := by
    rw [show (t : ℂ) ^ 4 = ((t ^ 4 : ℝ) : ℂ) by push_cast; rfl, neg_re, div_ofNat_re,
      re_mul_ofReal, neg_nonpos]
    positivity
  have hx : ‖-(g * (t : ℂ) ^ 4 / 24)‖ ^ N = ‖g‖ ^ N * t ^ (4 * N) / 24 ^ N := by
    rw [norm_neg, norm_div, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
      pow_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 4), div_pow, mul_pow, ← pow_mul,
      mul_comm 4 N]
  rw [norm_mul]
  calc _ ≤ ‖-(g * (t : ℂ) ^ 4 / 24)‖ ^ N / (N ! : ℝ) * ‖cexp (-(t : ℂ) ^ 2 / 2 + j * t)‖ :=
        mul_le_mul_of_nonneg_right (Complex.norm_exp_sub_sum_range_le_of_re_nonpos _ N hre)
          (norm_nonneg _)
    _ = _ := by
      rw [hx, norm_exp, re_neg_sq_div_two_add_mul]
      field_simp

/-- **The perturbation series of the quartic integral is asymptotic** on the closed half-plane
`0 ≤ re g`, with an explicit remainder: for every source `j` and every `N`,
`|Z(j, g) - ∑_{n < N} aₙ(j) gⁿ| ≤ |g|^N / (24^N N!) ∫ φ^(4N) exp(-φ² / 2 + re(j) φ) dφ`
(Borcherds–Barnard, §5). -/
theorem norm_quarticIntegral_sub_sum_le (j g : ℂ) (hg : 0 ≤ g.re) (N : ℕ) :
    ‖quarticIntegral j g - ∑ n ∈ range N, quarticCoefficient n j * g ^ n‖ ≤
      ‖g‖ ^ N / (24 ^ N * (N ! : ℝ)) *
        ∫ t : ℝ, t ^ (4 * N) * Real.exp (-t ^ 2 / 2 + j.re * t) := by
  set E : ℝ → ℂ := fun t ↦ cexp (-(t : ℂ) ^ 2 / 2 + j * t)
  set x : ℝ → ℂ := fun t ↦ g * (t : ℂ) ^ 4 / 24
  have hE (k : ℕ) : Integrable fun t : ℝ ↦ (t : ℂ) ^ k * E t :=
    integrable_pow_mul_cexp_neg_sq_div_two_add_mul k j
  have hterm (n : ℕ) : Integrable fun t : ℝ ↦ (-x t) ^ n / (n ! : ℂ) * E t := by
    refine ((hE (4 * n)).const_mul ((-g / 24) ^ n / (n ! : ℂ))).congr (ae_of_all _ fun t ↦ ?_)
    simp only [x]
    rw [pow_mul, show -(g * (t : ℂ) ^ 4 / 24) = -g / 24 * (t : ℂ) ^ 4 by ring, mul_pow]
    ring
  -- the difference is the integral of the Taylor remainder of `exp(-x)` against `E`
  have hdiff : quarticIntegral j g - ∑ n ∈ range N, quarticCoefficient n j * g ^ n =
      ∫ t : ℝ, (cexp (-x t) - ∑ n ∈ range N, (-x t) ^ n / (n ! : ℂ)) * E t := by
    simp_rw [quarticCoefficient_mul_pow, sub_mul, Finset.sum_mul]
    rw [integral_sub ((integrable_cexp_quartic hg j).congr (ae_of_all _ fun t ↦ ?_))
      (integrable_finsetSum _ fun n _ ↦ hterm n), integral_finsetSum _ fun n _ ↦ hterm n,
      quarticIntegral_def]
    · congr 1
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp only [E, x, ← Complex.exp_add]
      ring_nf
    · simp only [E, x, ← Complex.exp_add]
      ring_nf
  have hint : Integrable fun t : ℝ ↦ t ^ (4 * N) * Real.exp (-t ^ 2 / 2 + j.re * t) := by
    refine (hE (4 * N)).norm.congr (ae_of_all _ fun t ↦ ?_)
    simp only [E]
    rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, norm_exp, re_neg_sq_div_two_add_mul,
      pow_mul, pow_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 4), ← pow_mul]
  rw [hdiff, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hint.const_mul _)
    (ae_of_all _ (norm_exp_sub_sum_mul_cexp_le hg j N))

/-- At zero source the perturbative coefficients are
`aₙ(0) = (-1)ⁿ √(2π) (4n - 1)‼ / (24ⁿ n!)`, the Gaussian moment `∫ φ⁴ⁿ exp(-φ² / 2) dφ` being
`√(2π) (4n - 1)‼`. -/
@[simp]
theorem quarticCoefficient_zero_right (n : ℕ) :
    quarticCoefficient n 0 =
      (-1) ^ n * Real.sqrt (2 * Real.pi) * ((4 * n - 1)‼ : ℂ) / (24 ^ n * (n ! : ℂ)) := by
  have hmom := integral_pow_two_mul_mul_exp_neg_sq_div_two (2 * n)
  rw [← mul_assoc, show 2 * 2 * n = 4 * n by ring] at hmom
  have hint : (∫ t : ℝ, (t : ℂ) ^ (4 * n) * cexp (-(t : ℂ) ^ 2 / 2 + 0 * t)) =
      ((∫ t : ℝ, t ^ (4 * n) * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1
    ext t
    push_cast
    ring_nf
  rw [quarticCoefficient_def, hint, hmom]
  push_cast
  ring

/-- At zero source the remainder after `N` terms of the perturbation series is at most
`√(2π) (4N - 1)‼ / (24^N N!) |g|^N` on the closed half-plane `0 ≤ re g`. -/
theorem norm_quarticIntegral_zero_sub_sum_le {g : ℂ} (hg : 0 ≤ g.re) (N : ℕ) :
    ‖quarticIntegral 0 g - ∑ n ∈ range N, quarticCoefficient n 0 * g ^ n‖ ≤
      Real.sqrt (2 * Real.pi) * ((4 * N - 1)‼ : ℝ) / (24 ^ N * (N ! : ℝ)) * ‖g‖ ^ N := by
  have h := norm_quarticIntegral_sub_sum_le 0 g hg N
  have hmom := integral_pow_two_mul_mul_exp_neg_sq_div_two (2 * N)
  rw [← mul_assoc, show 2 * 2 * N = 4 * N by ring] at hmom
  simp only [zero_re, zero_mul, add_zero, hmom] at h
  refine h.trans_eq ?_
  ring

/-- The normalized coefficient `bₙ = (4n - 1)‼ / (24ⁿ n!)` grows by the factor
`(4n + 1)(4n + 3) / (24(n + 1))`. -/
private theorem doubleFactorial_div_succ (n : ℕ) :
    ((4 * (n + 1) - 1)‼ : ℝ) / (24 ^ (n + 1) * ((n + 1)! : ℝ)) =
      ((4 * n - 1)‼ : ℝ) / (24 ^ n * (n ! : ℝ)) *
        ((4 * n + 1) * (4 * n + 3) / (24 * (n + 1))) := by
  have h : (4 * (n + 1) - 1)‼ = (4 * n + 3) * ((4 * n + 1) * (4 * n - 1)‼) := by
    rw [show 4 * (n + 1) - 1 = 4 * n + 1 + 2 by omega, Nat.doubleFactorial_add_two,
      Nat.doubleFactorial_add_one]
  rw [h, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- **The perturbation series of the quartic integral diverges**: at zero source, for every
nonzero coupling `g`, the series `∑ aₙ(0) gⁿ` is not summable, because the ratio of consecutive
terms `(4n + 1)(4n + 3) |g| / (24(n + 1))` tends to infinity. Its radius of convergence is zero,
although every coefficient is finite and the partial sums are asymptotic to `Z(0, g)`
(`TauCeti.norm_quarticIntegral_zero_sub_sum_le`). -/
theorem not_summable_quarticCoefficient_zero_mul_pow {g : ℂ} (hg : g ≠ 0) :
    ¬Summable fun n ↦ quarticCoefficient n 0 * g ^ n := by
  have hnorm (n : ℕ) : ‖quarticCoefficient n 0 * g ^ n‖ =
      Real.sqrt (2 * Real.pi) * (((4 * n - 1)‼ : ℝ) / (24 ^ n * (n ! : ℝ))) * ‖g‖ ^ n := by
    rw [quarticCoefficient_zero_right, norm_mul, norm_div, norm_mul, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_natCast, Complex.norm_natCast,
      norm_pow]
    ring
  have hg0 : 0 < ‖g‖ := norm_pos_iff.mpr hg
  refine not_summable_of_ratio_norm_eventually_ge (r := 2) one_lt_two
    (Eventually.frequently (Eventually.of_forall fun n ↦ ?_)) ?_
  · rw [hnorm]
    have : (0 : ℝ) < (4 * n - 1)‼ := by exact_mod_cast Nat.doubleFactorial_pos _
    positivity
  · filter_upwards [eventually_ge_atTop ⌈3 / ‖g‖⌉₊] with n hn
    have hn' : 3 ≤ n * ‖g‖ := by
      rw [← div_le_iff₀ hg0]
      exact (Nat.ceil_le.mp hn)
    rw [hnorm, hnorm, doubleFactorial_div_succ, pow_succ]
    have hratio : 2 ≤ (4 * n + 1) * (4 * n + 3) / (24 * (n + 1)) * ‖g‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    calc 2 * (Real.sqrt (2 * Real.pi) * (((4 * n - 1)‼ : ℝ) / (24 ^ n * (n ! : ℝ))) * ‖g‖ ^ n)
        ≤ ((4 * n + 1) * (4 * n + 3) / (24 * (n + 1)) * ‖g‖) *
          (Real.sqrt (2 * Real.pi) * (((4 * n - 1)‼ : ℝ) / (24 ^ n * (n ! : ℝ))) * ‖g‖ ^ n) := by
          gcongr
      _ = _ := by ring

end TauCeti
