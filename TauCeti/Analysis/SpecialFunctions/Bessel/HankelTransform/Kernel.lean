/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.Rotation

/-!
# Derivatives of the kernel of the Hankel transform

The kernel of the Hankel transform of order `ν` is `r ↦ r J_ν(k r)`, with real `k` and `r`. This
file computes the two derivatives in `r` behind the operational rules of the transform: that of
the kernel, and that of the Wronskian-type boundary term
`W(r) = r (f'(r) J_ν(k r) − k f(r) J_ν'(k r))` for a function `f`. They do not
need the transform itself.

## Main results

* `Complex.hasDerivAt_ofReal_mul_besselJ_mul`: the derivative of `r ↦ r J_ν(k r)` at `r ≠ 0` is
  `(1 − ν) J_ν(k r) + k r J_{ν−1}(k r)`, for every complex order `ν` and every real `k`.
* `Complex.hasDerivAt_ofReal_mul_besselJ_mul'`: for `ν ≠ 0` it is
  `(k r / (2ν)) ((1 + ν) J_{ν−1}(k r) + (1 − ν) J_{ν+1}(k r))`.
* `Complex.hasDerivAt_besselJ_mul` and `Complex.hasDerivAt_besselJ_wronskian`: derivatives
  of `J_ν(k r) f(r)` and the adjacent-order form of the boundary term for all real `k` and `r ≠ 0`.
* `Complex.hasDerivAt_ofReal_mul_besselJ_wronskian`: the derivative of the boundary term `W`,
  at `r ≠ 0` with `k r ≥ 0`.

## References

* *NIST Digital Library of Mathematical Functions*, 10.6.1, <https://dlmf.nist.gov/10.6>.
* B. Braams, `lean-SFIT`, at `33d8c89`, files `SFIT/Hankel/Basic/Bessel.lean` and
  `SFIT/Hankel/Operational.lean`, <https://github.com/bjbraams/lean-SFIT>: the proofs are adapted
  from there.
-/

public section

open scoped Real

namespace Complex

private theorem comp_const_mul_ofReal {F : ℂ → ℂ} {F' k : ℂ} {r : ℝ}
    (h : HasDerivAt F F' (k * r)) :
    HasDerivAt (fun t : ℝ ↦ F (k * t)) (F' * k) r :=
  (h.comp (r : ℂ) (hasDerivAt_const_mul k)).comp_ofReal

/-- The kernel derivative where the argument `k r` is positive. -/
private theorem hasDerivAt_ofReal_mul_besselJ_mul_of_pos (ν : ℂ) {k r : ℝ} (hkr : 0 < k * r) :
    HasDerivAt (fun r : ℝ ↦ (r : ℂ) * besselJ ν (k * r))
      ((1 - ν) * besselJ ν (k * r) + k * r * besselJ (ν - 1) (k * r)) r := by
  have hz := ofReal_mul_ofReal_mem_slitPlane hkr
  have hJ := comp_const_mul_ofReal (hasDerivAt_besselJ' ν hz)
  refine ((hasDerivAt_id' (r : ℂ)).comp_ofReal.mul hJ).congr_deriv ?_
  have hk := left_ne_zero_of_mul (slitPlane_ne_zero hz)
  have hr := right_ne_zero_of_mul (slitPlane_ne_zero hz)
  field_simp
  ring

/-- **The derivative of the Hankel kernel**: for every complex order `ν`, every real `k` and every
real `r ≠ 0`, the derivative of `r J_ν(k r)` is `(1 − ν) J_ν(k r) + k r J_{ν−1}(k r)`. -/
theorem hasDerivAt_ofReal_mul_besselJ_mul (ν : ℂ) (k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r : ℝ ↦ (r : ℂ) * besselJ ν (k * r))
      ((1 - ν) * besselJ ν (k * r) + k * r * besselJ (ν - 1) (k * r)) r := by
  rcases lt_trichotomy (k * r) 0 with hkr | hkr | hkr
  · -- On the negative axis `J_μ(k t) = e^{μπi} J_μ(-k t)`, which reduces to a positive argument.
    have hneg (μ : ℂ) {t : ℝ} (ht : k * t < 0) :
        besselJ μ (k * t) = exp (μ * π * I) * besselJ μ ((-k : ℝ) * t) := by
      have ha : arg (↑(-k) * (t : ℂ)) ≤ 0 := by
        rw [← ofReal_mul, arg_ofReal_of_nonneg (by linarith)]
      simpa using besselJ_neg_of_arg_nonpos μ ha
    have h := (hasDerivAt_ofReal_mul_besselJ_mul_of_pos ν (k := -k) (r := r)
      (by linarith)).const_mul (exp (ν * π * I))
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [(continuous_const_mul k).continuousAt.eventually_lt_const hkr] with t ht
      rw [hneg ν ht]
      ring
    · rw [hneg ν hkr, hneg (ν - 1) hkr, show (ν - 1) * π * I = ν * π * I - π * I by ring,
        exp_sub, exp_pi_mul_I, ofReal_neg]
      ring
  · -- For `k = 0` the kernel is `r J_ν(0)`, and `J_ν(0) = 0` unless `ν = 0`.
    obtain rfl : k = 0 := (mul_eq_zero.1 hkr).resolve_right hr
    rcases eq_or_ne ν 0 with rfl | hν
    · simpa using (hasDerivAt_id' (r : ℂ)).comp_ofReal.mul_const (besselJ 0 0)
    · simpa [besselJ_zero, hν] using hasDerivAt_const r (0 : ℂ)
  · exact hasDerivAt_ofReal_mul_besselJ_mul_of_pos ν hkr

/-- The derivative of the Hankel kernel `r J_ν(k r)` in terms of the two adjacent orders: for
`ν ≠ 0`, every real `k` and every real `r ≠ 0`, it is
`(k r / (2ν)) ((1 + ν) J_{ν−1}(k r) + (1 − ν) J_{ν+1}(k r))`. -/
theorem hasDerivAt_ofReal_mul_besselJ_mul' {ν : ℂ} (hν : ν ≠ 0) (k : ℝ) {r : ℝ}
    (hr : r ≠ 0) :
    HasDerivAt (fun r : ℝ ↦ (r : ℂ) * besselJ ν (k * r))
      (k * r / (2 * ν) *
        ((1 + ν) * besselJ (ν - 1) (k * r) + (1 - ν) * besselJ (ν + 1) (k * r))) r := by
  refine (hasDerivAt_ofReal_mul_besselJ_mul ν k hr).congr_deriv ?_
  by_cases hk : k = 0
  · simp [hk, besselJ_zero, hν]
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr
  have hk0 : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk
  rw [eq_sub_of_add_eq' (besselJ_sub_one_add_besselJ_add_one ν (mul_ne_zero hk0 hr0))]
  field_simp
  ring

/-- Product rule for a profile weighted by `J_ν(k r)`, including negative arguments. -/
theorem hasDerivAt_besselJ_mul (ν : ℂ) (k : ℝ) {r : ℝ} (hr : r ≠ 0)
    {f : ℝ → ℂ} {d : ℂ} (hf : HasDerivAt f d r) :
    HasDerivAt (fun t : ℝ ↦ besselJ ν (k * t) * f t)
      (besselJ ν (k * r) * (d + ν / r * f r) - k * besselJ (ν + 1) (k * r) * f r) r := by
  have hr0 := ofReal_ne_zero.2 hr
  have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 r := (hasDerivAt_id' (r : ℂ)).comp_ofReal
  have h := (hasDerivAt_ofReal_mul_besselJ_mul ν k hr).mul (hf.fun_div hid hr0)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_ne_nhds hr] with t ht
    have ht0 := ofReal_ne_zero.2 ht
    simp only [Pi.mul_apply]
    field_simp
  · field_simp
    linear_combination -(f r) * two_mul_self_mul_besselJ ν (k * r)

/-- The weighted Wronskian derivative for all real frequencies, with the boundary term
expressed using adjacent orders so that it also applies on the branch cut. -/
theorem hasDerivAt_besselJ_wronskian (ν : ℂ) (k : ℝ) {r : ℝ} (hr : r ≠ 0)
    {f f' f'' : ℝ → ℂ} (hf : HasDerivAt f (f' r) r) (hf' : HasDerivAt f' (f'' r) r) :
    HasDerivAt (fun t : ℝ ↦ besselJ ν (k * t) * (t * f' t - ν * f t) +
        k * t * besselJ (ν + 1) (k * t) * f t)
      ((f'' r + f' r / r - ν ^ 2 / (r : ℂ) ^ 2 * f r) * besselJ ν (k * r) * r +
        k ^ 2 * (f r * besselJ ν (k * r) * r)) r := by
  have hr0 := ofReal_ne_zero.2 hr
  have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 r := (hasDerivAt_id' (r : ℂ)).comp_ofReal
  have h := hasDerivAt_ofReal_mul_besselJ_mul (ν + 1) k hr
  rw [add_sub_cancel_right] at h
  refine ((hasDerivAt_besselJ_mul ν k hr ((hid.mul hf').sub (hf.const_mul ν))).add
    ((h.const_mul (k : ℂ)).mul hf)).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · exact .of_forall fun t ↦ by simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, mul_assoc]
  · simp only [Pi.mul_apply, Pi.sub_apply]
    field_simp
    ring

/-- The derivative of the boundary term `W(r) = r (f'(r) J_ν(k r) − k f(r) J_ν'(k r))` of the
Bessel operator, when `r ≠ 0`, `k r ≥ 0`, `f` has derivative `f' r` at `r` and `f'` has derivative
`f'' r` there. By Bessel's equation it is
`(f'' + r⁻¹ f' − ν² r⁻² f)(r) J_ν(k r) r + k² f(r) J_ν(k r) r`. -/
theorem hasDerivAt_ofReal_mul_besselJ_wronskian (ν : ℂ) {k r : ℝ} (hr : r ≠ 0) (hkr : 0 ≤ k * r)
    {f f' f'' : ℝ → ℂ} (hf : HasDerivAt f (f' r) r) (hf' : HasDerivAt f' (f'' r) r) :
    HasDerivAt (fun r : ℝ ↦ (r : ℂ) *
        (f' r * besselJ ν (k * r) - k * f r * deriv (besselJ ν) (k * r)))
      ((f'' r + f' r / r - ν ^ 2 / (r : ℂ) ^ 2 * f r) * besselJ ν (k * r) * r +
        k ^ 2 * (f r * besselJ ν (k * r) * r)) r := by
  refine (hasDerivAt_besselJ_wronskian ν k hr hf hf').congr_of_eventuallyEq ?_
  rcases hkr.eq_or_lt with hkr | hkr
  · obtain rfl : k = 0 := (mul_eq_zero.1 hkr.symm).resolve_right hr
    exact .of_forall fun t ↦ by
      rcases eq_or_ne ν 0 with rfl | hν
      · simp [mul_comm, mul_left_comm, mul_assoc]
      · simp [besselJ_zero, hν]
  filter_upwards [(continuous_const_mul k).continuousAt.eventually_const_lt hkr] with t ht
  linear_combination -(f t) * mul_deriv_besselJ_eq_besselJ_add_one ν
    (ofReal_mul_ofReal_mem_slitPlane ht)

end Complex
