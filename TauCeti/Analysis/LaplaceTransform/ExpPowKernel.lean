/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.Analysis.SpecialFunctions.Exp.Taylor
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# The Laplace transform of `t ^ m * exp (-a t ^ p)` for a large variable

For `0 ≤ Re a` and `0 < Re s`, expanding `exp (-a t ^ p)` in powers of `t ^ p` under the integral
gives

`∫₀^∞ e^{-s t} t ^ m e^{-a t ^ p} dt =
  ∑_{k < N} (-a) ^ k / k! * (p k + m)! / s ^ (p k + m + 1) + R_N`

with `|R_N| ≤ |a| ^ N / N! * (p N + m)! / (Re s) ^ (p N + m + 1)` for every `N`. This is a case of
Watson's lemma, with an explicit bound for the remainder.

## Main results

* `TauCeti.integrableOn_cexp_neg_mul_mul_pow_mul_cexp_neg_mul_pow`: the integral converges
  absolutely.
* `TauCeti.norm_integral_cexp_neg_mul_mul_pow_mul_cexp_sub_sum_le`: the expansion with its
  remainder.

## References

* NIST Digital Library of Mathematical Functions, §2.3(ii), <https://dlmf.nist.gov/2.3.ii>.
-/

public section

open Complex MeasureTheory Set
open scoped Nat

namespace TauCeti

/-- For `0 ≤ Re a` and `0 < Re s` the function `e^{-s t} t ^ m e^{-a t ^ p}` is integrable on
`(0, ∞)`. -/
theorem integrableOn_cexp_neg_mul_mul_pow_mul_cexp_neg_mul_pow {a s : ℂ} (ha : 0 ≤ a.re)
    (hs : 0 < s.re) (m p : ℕ) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(s * t)) * ((t : ℂ) ^ m * cexp (-(a * (t : ℂ) ^ p))))
      (Ioi 0) := by
  refine (integrableOn_pow_mul_exp_neg_mul_Ioi m hs).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have h : Real.exp (-(a * (t : ℂ) ^ p)).re ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_re, ← ofReal_pow, re_mul_ofReal, neg_nonpos]
    positivity
  rw [norm_mul, norm_mul, norm_pow, norm_exp, norm_exp, neg_re, re_mul_ofReal, norm_real,
    Real.norm_of_nonneg ht.le, mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) h) (Real.exp_nonneg _)

/-- **The Laplace transform of `t ^ m * exp (-a t ^ p)` with an explicit remainder.** For
`0 ≤ Re a`, `0 < Re s` and every `N`, the integral `∫₀^∞ e^{-s t} t ^ m e^{-a t ^ p} dt` differs
from `∑_{k < N} (-a) ^ k / k! * (p k + m)! / s ^ (p k + m + 1)` by at most
`|a| ^ N / N! * (p N + m)! / (Re s) ^ (p N + m + 1)`. -/
theorem norm_integral_cexp_neg_mul_mul_pow_mul_cexp_sub_sum_le {a s : ℂ} (ha : 0 ≤ a.re)
    (hs : 0 < s.re) (m p N : ℕ) :
    ‖(∫ t in Ioi (0 : ℝ), cexp (-(s * t)) * ((t : ℂ) ^ m * cexp (-(a * (t : ℂ) ^ p)))) -
        ∑ k ∈ Finset.range N, (-a) ^ k / (k ! : ℂ) * (((p * k + m)! : ℂ) / s ^ (p * k + m + 1))‖ ≤
      ‖a‖ ^ N / (N ! : ℝ) * (((p * N + m)! : ℝ) / s.re ^ (p * N + m + 1)) := by
  have hL : HasLaplace (fun t : ℝ ↦ (t : ℂ) ^ m * cexp (-(a * (t : ℂ) ^ p))) s
      (∫ t in Ioi (0 : ℝ), cexp (-(s * t)) * ((t : ℂ) ^ m * cexp (-(a * (t : ℂ) ^ p)))) := by
    simpa only [smul_eq_mul, neg_mul] using Integrable.hasLaplace (s := s)
      (f := fun t : ℝ ↦ (t : ℂ) ^ m * cexp (-(a * (t : ℂ) ^ p))) (by
        simpa only [IntegrableOn, smul_eq_mul, neg_mul] using
          integrableOn_cexp_neg_mul_mul_pow_mul_cexp_neg_mul_pow ha hs m p)
  -- The remainder is the Laplace transform of `t ^ m` times the Taylor remainder of `exp`.
  have hR := (hL.sub (hasLaplace_sum (u := Finset.range N) fun k _ ↦
    (hasLaplace_pow (p * k + m) hs).const_smul ((-a) ^ k / (k ! : ℂ)))).integral_eq
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hR
  rw [← hR, ← integral_pow_mul_exp_neg_mul_Ioi (p * N + m) hs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((integrableOn_pow_mul_exp_neg_mul_Ioi (p * N + m) hs).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hT := norm_exp_sub_sum_range_le_of_re_nonpos (-(a * (t : ℂ) ^ p)) N (by
    rw [neg_re, ← ofReal_pow, re_mul_ofReal, neg_nonpos]
    positivity)
  have hsum : (t : ℂ) ^ m * cexp (-(a * (t : ℂ) ^ p)) -
      ∑ k ∈ Finset.range N, (-a) ^ k / (k ! : ℂ) * (t : ℂ) ^ (p * k + m) =
      (t : ℂ) ^ m * (cexp (-(a * (t : ℂ) ^ p)) -
        ∑ k ∈ Finset.range N, (-(a * (t : ℂ) ^ p)) ^ k / (k ! : ℂ)) := by
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← neg_mul, mul_pow, pow_add, pow_mul]
    ring
  rw [norm_neg, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ht.le] at hT
  rw [hsum, norm_mul, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ht.le, norm_exp, neg_mul,
    neg_re, re_mul_ofReal]
  calc Real.exp (-(s.re * t)) * (t ^ m * _)
      ≤ Real.exp (-(s.re * t)) * (t ^ m * ((‖a‖ * t ^ p) ^ N / (N ! : ℝ))) := by gcongr
    _ = ‖a‖ ^ N / (N ! : ℝ) * (t ^ (p * N + m) * Real.exp (-(s.re * t))) := by
      rw [mul_pow, pow_add, pow_mul]
      ring

end TauCeti
