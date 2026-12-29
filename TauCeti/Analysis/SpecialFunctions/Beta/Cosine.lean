/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Vertical

/-!
# Fourier integrals of powers of the cosine and the sine

For `Re a > 0` and every complex `b`, Cauchy's integral

```text
∫_{-π/2}^{π/2} (cos t)^{a−1} e^{ibt} dt = 2π Γ(a) 2^{−a} / (Γ((a + b + 1)/2) Γ((a − b + 1)/2))
```

is Cauchy's Beta integral `∫_ℝ (1 + ix)^{−p} (1 − ix)^{−q} dx` with `p = (a − b + 1)/2` and
`q = (a + b + 1)/2`, under the substitution `x = tan t`: the numbers `1 ± i tan t` have modulus
`1 / cos t` and argument `± t`. Its even part in `t` gives the cosine integral over `[0, π/2]`
(DLMF 5.12.5), and the shift `t ↦ t − π/2` gives the integral of `(sin t)^{a−1} e^{ibt}` over
`[0, π]` (DLMF 5.12.6).

All powers are principal, with nonnegative real bases. DLMF writes the right sides with
`1 / (a B((a + b + 1)/2, (a − b + 1)/2))`. The reciprocal Gamma factors used here also cover the
poles of `Γ((a ± b + 1)/2)`, where the integrals vanish.

## Main results

* `Complex.integral_cos_cpow_mul_exp`: the exponential integral over `[-π/2, π/2]`.
* `Complex.integral_cos_cpow_mul_cos`: the cosine integral over `[0, π/2]`, DLMF 5.12.5.
* `Complex.integral_sin_cpow_mul_exp`: the exponential integral over `[0, π]`, DLMF 5.12.6.

Each statement includes the integrability of the integrand.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999.
* R. B. Paris, D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University Press,
  2001, equation (3.3.41).
* NIST *Digital Library of Mathematical Functions*, 5.12.5 and 5.12.6, <https://dlmf.nist.gov/5.12>.
-/

public section

open MeasureTheory Set
open scoped Real

namespace Complex

/-- `1 + i tan t` has modulus `1 / cos t` and argument `t`, so that
`(1 + i tan t)^{−s} = (cos t)^s e^{−ist}` for `|t| < π/2`. -/
private theorem one_add_I_mul_tan_cpow_neg {t : ℝ} (ht : t ∈ Ioo (-(π / 2)) (π / 2)) (s : ℂ) :
    (1 + I * Real.tan t) ^ (-s) = (Real.cos t : ℂ) ^ s * exp (-(I * s * t)) := by
  have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ht
  have hc' : (Real.cos t : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have hbase : 1 + I * Real.tan t = ((Real.cos t)⁻¹ : ℝ) * exp (t * I) := by
    rw [exp_mul_I, Real.tan_eq_sin_div_cos]
    push_cast at hc' ⊢
    field_simp
  have hlog : log (exp (t * I)) = t * I :=
    log_exp (by simpa using (by linarith [ht.1, Real.pi_pos] : -π < t))
      (by simpa using (by linarith [ht.2, Real.pi_pos] : t ≤ π))
  rw [hbase, ofReal_mul_cpow (inv_nonneg.2 hc.le), cpow_def_of_ne_zero (exp_ne_zero _), hlog,
    ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hc.le]; exact Real.pi_ne_zero.symm),
    cpow_neg, inv_inv]
  congr 2
  ring

/-- The substitution `x = tan t` turns `(cos t)^{a−1} e^{ibt}` into the integrand
`(1 + ix)^{−(a−b+1)/2} (1 − ix)^{−(a+b+1)/2}` of Cauchy's Beta integral. -/
private theorem abs_inv_smul_cos_arctan_cpow_mul_exp (a b : ℂ) (x : ℝ) :
    |(1 + x ^ 2)⁻¹| • ((Real.cos (Real.arctan x) : ℂ) ^ (a - 1) * exp (I * b * Real.arctan x)) =
      (1 + I * x) ^ (-((a - b + 1) / 2)) * (1 - I * x) ^ (-((a + b + 1) / 2)) := by
  have ht := Real.arctan_mem_Ioo x
  have ht' : -Real.arctan x ∈ Ioo (-(π / 2)) (π / 2) := ⟨neg_lt_neg ht.2, neg_lt.1 ht.1⟩
  have hc : (Real.cos (Real.arctan x) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.cos_arctan_pos x).ne'
  have h1 := one_add_I_mul_tan_cpow_neg ht ((a - b + 1) / 2)
  have h2 := one_add_I_mul_tan_cpow_neg ht' ((a + b + 1) / 2)
  rw [Real.tan_arctan] at h1
  rw [Real.tan_neg, Real.tan_arctan, Real.cos_neg, ofReal_neg, mul_neg, ← sub_eq_add_neg] at h2
  rw [h1, h2, mul_mul_mul_comm, ← cpow_add _ _ hc, ← exp_add, abs_of_pos (by positivity),
    ← one_div, ← Real.cos_sq_arctan, real_smul, ← mul_assoc, ofReal_pow, ← cpow_ofNat,
    ← cpow_add _ _ hc]
  congr 2 <;> push_cast <;> ring

/-- **The Fourier integral of a power of the cosine**: for `Re a > 0` and every complex `b`,
`(cos t)^{a−1} e^{ibt}` is integrable on `[-π/2, π/2]` and its integral is
`2π Γ(a) 2^{−a} / (Γ((a + b + 1)/2) Γ((a − b + 1)/2))`. -/
theorem integral_cos_cpow_mul_exp {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    IntervalIntegrable (fun t : ℝ => (Real.cos t : ℂ) ^ (a - 1) * exp (I * b * t)) volume
      (-(π / 2)) (π / 2) ∧
    ∫ t in -(π / 2)..π / 2, (Real.cos t : ℂ) ^ (a - 1) * exp (I * b * t) =
      2 * π * Gamma a * 2 ^ (-a) * (Gamma ((a + b + 1) / 2))⁻¹ * (Gamma ((a - b + 1) / 2))⁻¹ := by
  have hsum : (a - b + 1) / 2 + (a + b + 1) / 2 = a + 1 := by ring
  obtain ⟨hi, h⟩ := integral_vertical_beta ((a - b + 1) / 2) (b := (a + b + 1) / 2) (w := 1)
    (z := 1) (by simp) (by simp) (by rw [hsum]; simpa using ha)
  have hle : -(π / 2) ≤ π / 2 := by linarith [Real.pi_pos]
  have hd (x : ℝ) (_ : x ∈ univ) : HasDerivWithinAt Real.arctan (1 + x ^ 2)⁻¹ univ x :=
    (Real.hasDerivAt_arctan' x).hasDerivWithinAt
  have himage : Real.arctan '' univ = Ioo (-(π / 2)) (π / 2) := by
    rw [image_univ, Real.range_arctan]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle, ← himage,
      integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hd
        Real.arctan_injective.injOn, integrableOn_univ]
    simpa only [abs_inv_smul_cos_arctan_cpow_mul_exp] using hi
  · rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo, ← himage,
      integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd
        Real.arctan_injective.injOn, setIntegral_univ]
    simp only [abs_inv_smul_cos_arctan_cpow_mul_exp]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hexp : 1 - (a - b + 1) / 2 - (a + b + 1) / 2 = -a := by ring
    rw [hsum, add_sub_cancel_right, hexp, one_add_one_eq_two] at h
    field_simp at h ⊢
    linear_combination h

/-- **DLMF 5.12.5**, in reciprocal-Gamma form: for `Re a > 0` and every complex `b`,
`(cos t)^{a−1} cos (bt)` is integrable on `[0, π/2]` and its integral is
`π Γ(a) 2^{−a} / (Γ((a + b + 1)/2) Γ((a − b + 1)/2))`. -/
theorem integral_cos_cpow_mul_cos {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    IntervalIntegrable (fun t : ℝ => (Real.cos t : ℂ) ^ (a - 1) * cos (b * t)) volume 0 (π / 2) ∧
    ∫ t in 0..π / 2, (Real.cos t : ℂ) ^ (a - 1) * cos (b * t) =
      π * Gamma a * 2 ^ (-a) * (Gamma ((a + b + 1) / 2))⁻¹ * (Gamma ((a - b + 1) / 2))⁻¹ := by
  obtain ⟨hi, h⟩ := integral_cos_cpow_mul_exp ha b
  set f : ℝ → ℂ := fun t => (Real.cos t : ℂ) ^ (a - 1) * exp (I * b * t) with hf
  have hπ : 0 ≤ π / 2 := by positivity
  have hneg : IntervalIntegrable f volume (-(π / 2)) 0 := hi.mono_set
    (uIcc_subset_uIcc_left (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hπ⟩))
  have hpos : IntervalIntegrable f volume 0 (π / 2) := hi.mono_set
    (uIcc_subset_uIcc_right (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hπ⟩))
  have hneg' : IntervalIntegrable (fun t => f (-t)) volume 0 (π / 2) := by
    simpa using hneg.symm.comp_sub_left 0
  -- The integrand is the average of `f t` and `f (-t)`.
  have heven (t : ℝ) : (Real.cos t : ℂ) ^ (a - 1) * cos (b * t) = 2⁻¹ * (f t + f (-t)) := by
    simp only [hf, Real.cos_neg, ofReal_neg, cos]
    ring_nf
  simp only [heven]
  refine ⟨(hpos.add hneg').const_mul _, ?_⟩
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hpos hneg',
    intervalIntegral.integral_comp_neg, neg_zero, add_comm,
    intervalIntegral.integral_add_adjacent_intervals hneg hpos, h]
  ring

/-- **DLMF 5.12.6**, in reciprocal-Gamma form: for `Re a > 0` and every complex `b`,
`(sin t)^{a−1} e^{ibt}` is integrable on `[0, π]` and its integral is
`π e^{iπb/2} Γ(a) 2^{1−a} / (Γ((a + b + 1)/2) Γ((a − b + 1)/2))`. -/
theorem integral_sin_cpow_mul_exp {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    IntervalIntegrable (fun t : ℝ => (Real.sin t : ℂ) ^ (a - 1) * exp (I * b * t)) volume 0 π ∧
    ∫ t in 0..π, (Real.sin t : ℂ) ^ (a - 1) * exp (I * b * t) =
      π * exp (I * π * b / 2) * Gamma a * 2 ^ (1 - a) * (Gamma ((a + b + 1) / 2))⁻¹ *
        (Gamma ((a - b + 1) / 2))⁻¹ := by
  obtain ⟨hi, h⟩ := integral_cos_cpow_mul_exp ha b
  set f : ℝ → ℂ := fun t => (Real.cos t : ℂ) ^ (a - 1) * exp (I * b * t) with hf
  have hshift (t : ℝ) : (Real.sin t : ℂ) ^ (a - 1) * exp (I * b * t) =
      exp (I * π * b / 2) * f (t - π / 2) := by
    simp only [hf]
    rw [Real.cos_sub_pi_div_two, mul_left_comm, ← exp_add]
    congr 2
    push_cast
    ring
  simp only [hshift]
  constructor
  · have := (hi.comp_sub_right (π / 2)).const_mul (exp (I * π * b / 2))
    simpa using this
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right, zero_sub,
      sub_half, h, cpow_sub _ _ two_ne_zero, cpow_one, cpow_neg]
    ring

end Complex
