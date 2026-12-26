/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.RingTheory.Polynomial.Hermite.Derivative
import TauCeti.RingTheory.Polynomial.Hermite.Heat

/-!
# Gaussian Fourier moments and Hermite polynomials

The Fourier transform of a monomial times the Gaussian `exp (-s²/2)` is the
probabilists' Hermite polynomial times the Gaussian `exp (-y²/2)`, with factor
`√(2π) (-i)ⁿ`. The formula uses angular frequency, so its kernel is `exp (-iys)`,
and holds for every complex frequency `y`. Its restriction to real frequencies supplies
an integral representation suitable for uniform bounds on the Gaussian-weighted
Hermite polynomials.

The proof starts with Mathlib's `fourierIntegral_gaussian` and uses integration
by parts together with the three-term Hermite recurrence.

The same integrability, `TauCeti.integrable_pow_mul_cexp_neg_sq_div_two_add_mul`, holds for the
Gaussian `exp (-s²/2 + js)` with an arbitrary complex linear term `j`, whose exponent has real part
`-s²/2 + re(j) s` (`TauCeti.re_neg_sq_div_two_add_mul`).

The representation also holds on every horizontal line `s ↦ s + c`, `c ∈ ℂ`, of the
integration variable (`TauCeti.integral_add_pow_mul_cexp_neg_sq_div_two_sub_I_mul`), where the
integrand stays integrable (`TauCeti.integrable_add_pow_mul_cexp_neg_sq_div_two_sub_I_mul`):
moving the line of integration is how saddle-point arguments for the Hermite polynomials begin.
Both proofs expand `(s + c)ⁿ` binomially; the representation then recombines the resulting Hermite
polynomials at `y - i c` by the Appell identity `TauCeti.aeval_hermite_add`.

## References

* NIST DLMF, [18.10.10](https://dlmf.nist.gov/18.10#E10), after rescaling from
  the physicists' to the probabilists' Hermite polynomials and reversing the
  Fourier-frequency sign.
-/

public section

namespace TauCeti

open MeasureTheory Polynomial Real Complex

/-- Polynomial moments of the angular-frequency Gaussian Fourier kernel are integrable
at every complex frequency. -/
theorem integrable_pow_mul_cexp_neg_sq_div_two_sub_I_mul (n : ℕ) (y : ℂ) :
    Integrable (fun s : ℝ => (s : ℂ) ^ n *
      Complex.exp (-(s : ℂ) ^ 2 / 2 - Complex.I * y * s)) := by
  have hint := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num)
    (s := (n : ℝ)) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n))
  simp only [Real.rpow_natCast] at hint
  apply (hint.norm.const_mul (Real.exp (y.im ^ 2))).mono' (by fun_prop)
  filter_upwards [] with s
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    abs_exp]
  have hre : (-(s : ℂ) ^ 2 / 2 - I * y * s).re = -s ^ 2 / 2 + y.im * s := by
    simp [Complex.mul_re, Complex.mul_im, pow_two]
  rw [hre]
  calc
    |s| ^ n * Real.exp (-s ^ 2 / 2 + y.im * s) ≤
        |s| ^ n * Real.exp (y.im ^ 2 - 1 / 4 * s ^ 2) := by
      gcongr
      nlinarith [sq_nonneg (s / 2 - y.im)]
    _ = _ := by
      rw [sub_eq_add_neg, Real.exp_add, neg_mul]
      ring

/-- The real part of the Gaussian exponent `-s² / 2 + j s` with a complex linear term. -/
theorem re_neg_sq_div_two_add_mul (j : ℂ) (s : ℝ) :
    (-(s : ℂ) ^ 2 / 2 + j * s).re = -s ^ 2 / 2 + j.re * s := by
  simp only [← Complex.ofReal_pow, Complex.add_re, Complex.neg_re, Complex.div_ofNat_re,
    Complex.re_mul_ofReal, Complex.ofReal_re]

/-- A monomial times the Gaussian `exp (-s² / 2 + j s)` with a complex linear term is integrable;
this is `TauCeti.integrable_pow_mul_cexp_neg_sq_div_two_sub_I_mul` at the frequency `I * j`. -/
theorem integrable_pow_mul_cexp_neg_sq_div_two_add_mul (n : ℕ) (j : ℂ) :
    Integrable (fun s : ℝ => (s : ℂ) ^ n * Complex.exp (-(s : ℂ) ^ 2 / 2 + j * s)) := by
  refine (integrable_pow_mul_cexp_neg_sq_div_two_sub_I_mul n (I * j)).congr
    (ae_of_all _ fun s ↦ ?_)
  simp only
  congr 2
  linear_combination (-(j * s)) * I_sq

private theorem integral_pow_mul_cexp_recurrence (n : ℕ) (y : ℂ) :
    (∫ s : ℝ, (s : ℂ) ^ (n + 1) * Complex.exp (-(s : ℂ) ^ 2 / 2 - I * y * s)) =
      -I * y * (∫ s : ℝ, (s : ℂ) ^ n *
        Complex.exp (-(s : ℂ) ^ 2 / 2 - I * y * s)) +
      n * (∫ s : ℝ, (s : ℂ) ^ (n - 1) *
        Complex.exp (-(s : ℂ) ^ 2 / 2 - I * y * s)) := by
  let g : ℝ → ℂ := fun s => Complex.exp (-(s : ℂ) ^ 2 / 2 - I * y * s)
  have hint (k : ℕ) : Integrable (fun s : ℝ => (s : ℂ) ^ k * g s) :=
    integrable_pow_mul_cexp_neg_sq_div_two_sub_I_mul k y
  have hpow (s : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ) ^ n)
      ((n : ℂ) * (s : ℂ) ^ (n - 1)) s := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := s)).fun_pow n
  have hg (s : ℝ) : HasDerivAt g ((-(s : ℂ) - I * y) * g s) s := by
    have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := by
      simpa using! Complex.ofRealCLM.hasDerivAt (x := s)
    convert (((hid.fun_pow 2).fun_neg.div_const 2).fun_sub
      (hid.const_mul (I * y))).cexp using 1
    simp only [g, Nat.cast_ofNat, mul_one]
    ring
  have huv' : Integrable (fun s : ℝ => (s : ℂ) ^ n * (-(s : ℂ) - I * y) * g s) := by
    convert ((hint (n + 1)).neg.sub ((hint n).const_mul (I * y))) using 1
    funext s
    simp only [Pi.sub_apply, Pi.neg_apply, pow_succ]
    ring
  have hu'v : Integrable (fun s : ℝ => (n : ℂ) * (s : ℂ) ^ (n - 1) * g s) := by
    simpa only [mul_assoc] using (hint (n - 1)).const_mul (n : ℂ)
  -- Integrate by parts; integrability supplies the vanishing boundary terms.
  have h := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L := ContinuousLinearMap.mul ℝ ℂ)
    (fun s _ => hpow s) (fun s _ => hg s)
    (by simpa only [ContinuousLinearMap.mul_apply', mul_assoc] using! huv')
    (by simpa only [ContinuousLinearMap.mul_apply'] using! hu'v)
    (by simpa only [ContinuousLinearMap.mul_apply'] using! hint n)
  simp only [ContinuousLinearMap.mul_apply'] at h
  have heq : (fun s : ℝ => (s : ℂ) ^ n * ((-(s : ℂ) - I * y) * g s)) =
      fun s : ℝ => -((s : ℂ) ^ (n + 1) * g s) - I * y * ((s : ℂ) ^ n * g s) := by
    funext s
    rw [pow_succ]
    ring
  have hneg : Integrable (fun s : ℝ => -((s : ℂ) ^ (n + 1) * g s)) := by
    simpa only [Pi.neg_apply] using! (hint (n + 1)).neg
  rw [heq, integral_sub hneg ((hint n).const_mul _), integral_neg,
    integral_const_mul] at h
  simp only [mul_assoc] at h
  rw [integral_const_mul] at h
  dsimp only [g] at h
  linear_combination -h

/-- Fourier representation of the probabilists' Hermite polynomial times its Gaussian weight,
valid at every complex frequency. -/
theorem integral_pow_mul_cexp_neg_sq_div_two_sub_I_mul (n : ℕ) (y : ℂ) :
    (∫ s : ℝ, (s : ℂ) ^ n *
      Complex.exp (-(s : ℂ) ^ 2 / 2 - Complex.I * y * s)) =
    (Real.sqrt (2 * Real.pi) : ℂ) * (-Complex.I) ^ n *
      Polynomial.aeval y (Polynomial.hermite n) * Complex.exp (-y ^ 2 / 2) := by
  have hzero : (∫ s : ℝ, (s : ℂ) ^ 0 *
      Complex.exp (-(s : ℂ) ^ 2 / 2 - I * y * s)) =
      (Real.sqrt (2 * π) : ℂ) * Complex.exp (-y ^ 2 / 2) := by
    have h := fourierIntegral_gaussian (b := (1 / 2 : ℂ)) (by norm_num) (-y)
    have hconst : (π / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * π) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      push_cast
      congr 1
      ring_nf
    rw [hconst] at h
    convert h using 1
    · congr 1
      funext s
      rw [pow_zero, one_mul, ← Complex.exp_add]
      congr 1
      ring
    · congr 1
      congr 1
      ring
  induction n using Nat.twoStepInduction with
  | zero => simpa using hzero
  | one =>
      rw [integral_pow_mul_cexp_recurrence, hzero]
      simp only [Nat.cast_zero, zero_mul, add_zero, pow_one, hermite_one, aeval_X]
      ring
  | more n hn hn' =>
      rw [integral_pow_mul_cexp_recurrence,
        Nat.add_sub_cancel, hn, hn', aeval_hermite_add_two, pow_succ, pow_succ, Nat.cast_add,
        Nat.cast_one]
      ring_nf
      simp [I_sq]

/-- The shifted Gaussian moment expands binomially into unshifted Gaussian moments at the
frequency `y - i c`. -/
private theorem add_pow_mul_cexp_neg_sq_div_two_sub_I_mul_eq_sum (n : ℕ) (c y : ℂ) (s : ℝ) :
    ((s : ℂ) + c) ^ n * Complex.exp (-((s : ℂ) + c) ^ 2 / 2 - I * y * ((s : ℂ) + c)) =
      ∑ m ∈ Finset.range (n + 1), (n.choose m : ℂ) * c ^ m * Complex.exp (-c ^ 2 / 2 - I * y * c) *
        ((s : ℂ) ^ (n - m) * Complex.exp (-(s : ℂ) ^ 2 / 2 - I * (y - I * c) * s)) := by
  have hexp : -((s : ℂ) + c) ^ 2 / 2 - I * y * ((s : ℂ) + c) =
      (-(s : ℂ) ^ 2 / 2 - I * (y - I * c) * s) + (-c ^ 2 / 2 - I * y * c) := by
    linear_combination (-(c * s)) * I_sq
  rw [hexp, Complex.exp_add, add_comm (s : ℂ) c, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- The summands of `add_pow_mul_cexp_neg_sq_div_two_sub_I_mul_eq_sum` are integrable. -/
private theorem integrable_choose_mul_pow_mul_cexp (n m : ℕ) (c y : ℂ) :
    Integrable (fun s : ℝ => (n.choose m : ℂ) * c ^ m * Complex.exp (-c ^ 2 / 2 - I * y * c) *
      ((s : ℂ) ^ (n - m) * Complex.exp (-(s : ℂ) ^ 2 / 2 - I * (y - I * c) * s))) :=
  (integrable_pow_mul_cexp_neg_sq_div_two_sub_I_mul (n - m) (y - I * c)).const_mul _

/-- The shifted Gaussian moment `s ↦ (s + c)ⁿ exp(-(s + c)²/2 - i y (s + c))` is integrable for
every complex shift `c` and complex frequency `y`. -/
theorem integrable_add_pow_mul_cexp_neg_sq_div_two_sub_I_mul (n : ℕ) (c y : ℂ) :
    Integrable fun s : ℝ => ((s : ℂ) + c) ^ n *
      Complex.exp (-((s : ℂ) + c) ^ 2 / 2 - Complex.I * y * ((s : ℂ) + c)) := by
  simp_rw [add_pow_mul_cexp_neg_sq_div_two_sub_I_mul_eq_sum]
  exact integrable_finsetSum _ fun m _ => integrable_choose_mul_pow_mul_cexp n m c y

/-- **Fourier representation of the Hermite polynomials on a shifted line.** For every complex
shift `c` and complex frequency `y`, moving the line of integration of
`TauCeti.integral_pow_mul_cexp_neg_sq_div_two_sub_I_mul` from `ℝ` to `ℝ + c` does not change
its value: `∫ (s + c)ⁿ exp(-(s + c)²/2 - i y (s + c)) ds = √(2π) (-i)ⁿ Hₙ(y) exp(-y²/2)`. -/
theorem integral_add_pow_mul_cexp_neg_sq_div_two_sub_I_mul (n : ℕ) (c y : ℂ) :
    (∫ s : ℝ, ((s : ℂ) + c) ^ n *
      Complex.exp (-((s : ℂ) + c) ^ 2 / 2 - Complex.I * y * ((s : ℂ) + c))) =
    (Real.sqrt (2 * Real.pi) : ℂ) * (-Complex.I) ^ n *
      Polynomial.aeval y (Polynomial.hermite n) * Complex.exp (-y ^ 2 / 2) := by
  simp_rw [add_pow_mul_cexp_neg_sq_div_two_sub_I_mul_eq_sum]
  rw [integral_finsetSum _ fun m _ => integrable_choose_mul_pow_mul_cexp n m c y]
  simp_rw [integral_const_mul, integral_pow_mul_cexp_neg_sq_div_two_sub_I_mul]
  have he : Complex.exp (-c ^ 2 / 2 - I * y * c) * Complex.exp (-(y - I * c) ^ 2 / 2) =
      Complex.exp (-y ^ 2 / 2) := by
    rw [← Complex.exp_add]
    congr 1
    linear_combination (-(c ^ 2 / 2)) * I_sq
  have happ := aeval_hermite_add n (y - I * c) (I * c)
  rw [sub_add_cancel] at happ
  rw [happ, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : n - m + m = n := Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  have hI : (-I) ^ n * (I * c) ^ m = c ^ m * (-I) ^ (n - m) := by
    conv_lhs => rw [← hmn, pow_add, mul_pow, mul_assoc, ← mul_assoc ((-I) ^ m), ← mul_pow]
    simp [mul_comm]
  linear_combination -(Real.sqrt (2 * Real.pi) : ℂ) * (n.choose m : ℂ) *
      aeval (y - I * c) (hermite (n - m)) * Complex.exp (-y ^ 2 / 2) * hI +
    (Real.sqrt (2 * Real.pi) : ℂ) * (n.choose m : ℂ) * c ^ m * (-I) ^ (n - m) *
      aeval (y - I * c) (hermite (n - m)) * he

end TauCeti
