/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.PDF
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Gaussian integrals against a positive part

For a real Gaussian law the function `x (x - k)⁺` is integrable, and for the standard Gaussian law
`∫ x (x - k)⁺ dΦ(x) = P(X > k)`, from `x (x - k) φ(x) = (-(x - k) φ(x))' + φ(x)` on `(k, ∞)`.
The stop-loss transform of the standard Gaussian law is `∫ (x - k)⁺ dΦ(x) = φ(k) - k P(X > k)`,
from `x φ(x) = (-φ(x))'`.

## Main results

* `TauCeti.Probability.integrable_mul_max_sub_gaussianReal`: `x (x - k)⁺` is integrable.
* `TauCeti.Probability.integral_mul_max_sub_gaussianReal`: `∫ x (x - k)⁺ dΦ(x) = P(X > k)` for
  the standard Gaussian law `Φ`.
* `TauCeti.Probability.integral_max_sub_gaussianReal`: `∫ (x - k)⁺ dΦ(x) = φ(k) - k P(X > k)`.

Adapted from the project `lean-CKSD` (`https://github.com/bjbraams/lean-CKSD`), file
`CKSD/Asymptotics/Robustness.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace TauCeti.Probability

/-- For a real Gaussian law, `x (x - k)⁺` is integrable. -/
theorem integrable_mul_max_sub_gaussianReal (μ : ℝ) (v : ℝ≥0) (k : ℝ) :
    Integrable (fun x ↦ x * max (x - k) 0) (gaussianReal μ v) := by
  have h2 := TauCeti.integrable_pow_gaussianReal μ v 2
  have h1 : Integrable (fun x : ℝ ↦ x) (gaussianReal μ v) := by
    simpa using TauCeti.integrable_pow_gaussianReal μ v 1
  refine (h2.add (h1.norm.const_mul |k|)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  simp only [norm_mul, Real.norm_eq_abs]
  have : |max (x - k) 0| ≤ |x| + |k| := by
    rcases le_total (x - k) 0 with h | h
    · simp only [max_eq_right h, abs_zero]
      positivity
    · rw [max_eq_left h, abs_of_nonneg h]
      linarith [le_abs_self x, neg_abs_le k]
  calc |x| * |max (x - k) 0| ≤ |x| * (|x| + |k|) := by gcongr
    _ = x ^ 2 + |k| * |x| := by rw [mul_add, ← sq, sq_abs]; ring

/-- For the standard Gaussian law, `∫ x (x - k)⁺ dΦ(x) = P(X > k)`. -/
theorem integral_mul_max_sub_gaussianReal (k : ℝ) :
    ∫ x, x * max (x - k) 0 ∂gaussianReal 0 1 = (gaussianReal 0 1).real (Ioi k) := by
  set p := gaussianPDFReal 0 1
  have hint (n : ℕ) : Integrable (fun x : ℝ ↦ p x * x ^ n) := by
    simpa [smul_eq_mul] using (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero).1 (TauCeti.integrable_pow_gaussianReal 0 1 n)
  have h0 : Integrable p := by simpa using hint 0
  have h1 : Integrable fun x ↦ p x * x := by simpa using hint 1
  set F : ℝ → ℝ := fun x ↦ -(x - k) * p x with hF
  set F' : ℝ → ℝ := fun x ↦ -p x + (x - k) * x * p x with hF'
  have hderiv (x : ℝ) : HasDerivAt F (F' x) x := by
    convert ((hasDerivAt_id x).sub_const k).neg.mul (hasDerivAt_gaussianPDFReal 0 1 x) using 1
    · funext y
      simp [hF, p]
    · simp [hF', p]
      ring
  have hFint : Integrable F := by
    have : Integrable (fun x ↦ -(p x * x) + k * p x) := (h1.neg).add (h0.const_mul k)
    refine this.congr (ae_of_all _ fun x ↦ ?_)
    simp only [hF]
    ring
  have hF'int : Integrable F' := by
    have : Integrable (fun x ↦ -p x + p x * x ^ 2 - k * (p x * x)) :=
      ((h0.neg).add (hint 2)).sub (h1.const_mul k)
    refine this.congr (ae_of_all _ fun x ↦ ?_)
    simp only [hF']
    ring
  have hI : ∫ x in Ioi k, F' x = 0 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto (hderiv k).continuousAt.continuousWithinAt
      (fun x _ ↦ hderiv x) hF'int.integrableOn
      (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := k) (fun x _ ↦ hderiv x)
        hF'int.integrableOn hFint.integrableOn)]
    simp [hF]
  have hP := measureReal_gaussianReal_eq_setIntegral 0 one_ne_zero (Ioi k)
  rw [hP, integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi k)]
  · calc ∫ x in Ioi k, p x • (x * max (x - k) 0) = ∫ x in Ioi k, (F' x + p x) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
          rw [max_eq_left (sub_nonneg.2 (le_of_lt hx))]
          simp only [smul_eq_mul, hF']
          ring
      _ = ∫ x in Ioi k, p x := by
          rw [integral_add hF'int.integrableOn h0.integrableOn, hI, zero_add]
  · intro x hx
    rw [max_eq_right (sub_nonpos.2 (not_lt.1 hx)), mul_zero, smul_zero]

/-- **The stop-loss transform of the standard Gaussian law.** For a standard normal `X` with
density `φ`, `E (X - k)⁺ = φ(k) - k P(X > k)`. -/
theorem integral_max_sub_gaussianReal (k : ℝ) :
    ∫ x, max (x - k) 0 ∂gaussianReal 0 1 =
      gaussianPDFReal 0 1 k - k * (gaussianReal 0 1).real (Ioi k) := by
  set p := gaussianPDFReal 0 1
  have hint (n : ℕ) : Integrable (fun x : ℝ ↦ p x * x ^ n) := by
    simpa [smul_eq_mul] using (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero).1 (TauCeti.integrable_pow_gaussianReal 0 1 n)
  have h0 : Integrable p := by simpa using hint 0
  have h1 : Integrable fun x ↦ x * p x := by simpa [mul_comm] using hint 1
  -- `-φ` is an antiderivative of `x φ(x)`, and it tends to `0` at `∞`
  have hderiv (x : ℝ) : HasDerivAt (fun x ↦ -p x) (x * p x) x := by
    convert (hasDerivAt_gaussianPDFReal 0 1 x).neg using 1
    simp [p]
  have hI : ∫ x in Ioi k, x * p x = p k := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto (hderiv k).continuousAt.continuousWithinAt
      (fun x _ ↦ hderiv x) h1.integrableOn
      (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := k) (fun x _ ↦ hderiv x)
        h1.integrableOn h0.neg.integrableOn)]
    ring
  rw [measureReal_gaussianReal_eq_setIntegral 0 one_ne_zero (Ioi k),
    integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi k)]
  · calc ∫ x in Ioi k, p x • max (x - k) 0 = ∫ x in Ioi k, (x * p x - k * p x) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
          rw [max_eq_left (sub_nonneg.2 (le_of_lt hx)), smul_eq_mul]
          ring
      _ = p k - k * ∫ x in Ioi k, p x := by
          rw [integral_sub h1.integrableOn (h0.const_mul k).integrableOn, hI, integral_const_mul]
  · intro x hx
    rw [max_eq_right (sub_nonpos.2 (not_lt.1 hx)), smul_zero]

end TauCeti.Probability
