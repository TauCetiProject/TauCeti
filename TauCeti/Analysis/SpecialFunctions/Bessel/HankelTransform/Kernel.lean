/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic

/-!
# Derivatives of the kernel of the Hankel transform

The kernel of the Hankel transform of order `ν` is `r ↦ r J_ν(k r)`, with real `r`. This
file computes the derivatives in `r` behind the operational rules of the transform: that of
the kernel, and that of the Wronskian-type boundary term
`W(r) = r (f'(r) J_ν(k r) − k f(r) J_ν'(k r))` for a function `f`. They do not
need the transform itself. The derivative of the symmetric kernel `r^{1/2} J_ν(k r)` is used
to compare the truncated inversion kernel with its leading form.

## Main results

* `Complex.hasDerivAt_ofReal_mul_besselJ_mul`: the derivative of `r ↦ r J_ν(k r)` at `r ≠ 0` is
  `(1 − ν) J_ν(k r) + k r J_{ν−1}(k r)`, for every complex order `ν` and every complex `k`.
* `Complex.hasDerivAt_ofReal_mul_besselJ_mul'`: for `ν ≠ 0` it is
  `(k r / (2ν)) ((1 + ν) J_{ν−1}(k r) + (1 − ν) J_{ν+1}(k r))`.
* `Complex.hasDerivAt_sqrt_mul_besselJ_const_mul` and
  `Complex.hasDerivAt_sqrt_mul_besselJ_const_mul'`: the derivative of `r ↦ r^{1/2} J_ν(k r)` at
  `r ≠ 0`, in terms of `J_{ν+1}` and of `J_{ν−1}`.
* `Complex.hasDerivAt_besselJ_const_mul_ofReal_mul` and
  `Complex.hasDerivAt_besselJ_wronskian`: derivatives
  of `J_ν(k r) f(r)` and the adjacent-order form of the boundary term for all complex `k`
  and real `r ≠ 0`.
* `Complex.hasDerivAt_ofReal_mul_besselJ_wronskian`: the derivative of the boundary term `W`,
  at `r ≠ 0` with `k r ≥ 0`.

## References

* *NIST Digital Library of Mathematical Functions*, 10.6.1, <https://dlmf.nist.gov/10.6>.
* B. Braams, `lean-SFIT`, at `33d8c89`, files `SFIT/Hankel/Basic/Bessel.lean` and
  `SFIT/Hankel/Operational.lean`, <https://github.com/bjbraams/lean-SFIT>: the proofs are adapted
  from there.
-/

public section

namespace Complex

/-- **The derivative of the Hankel kernel**: for every complex order `ν`, every complex `k` and
every real `r ≠ 0`, the derivative of `r J_ν(k r)` is `(1 − ν) J_ν(k r) + k r J_{ν−1}(k r)`. -/
theorem hasDerivAt_ofReal_mul_besselJ_mul (ν k : ℂ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r : ℝ ↦ (r : ℂ) * besselJ ν (k * r))
      ((1 - ν) * besselJ ν (k * r) + k * r * besselJ (ν - 1) (k * r)) r := by
  refine ((hasDerivAt_id' (r : ℂ)).comp_ofReal.mul
    (hasDerivAt_besselJ_const_mul_ofReal' ν k hr)).congr_deriv ?_
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr
  field_simp
  ring

/-- The derivative of the Hankel kernel `r J_ν(k r)` in terms of the two adjacent orders: for
`ν ≠ 0`, every complex `k` and every real `r ≠ 0`, it is
`(k r / (2ν)) ((1 + ν) J_{ν−1}(k r) + (1 − ν) J_{ν+1}(k r))`. -/
theorem hasDerivAt_ofReal_mul_besselJ_mul' {ν : ℂ} (hν : ν ≠ 0) (k : ℂ) {r : ℝ}
    (hr : r ≠ 0) :
    HasDerivAt (fun r : ℝ ↦ (r : ℂ) * besselJ ν (k * r))
      (k * r / (2 * ν) *
        ((1 + ν) * besselJ (ν - 1) (k * r) + (1 - ν) * besselJ (ν + 1) (k * r))) r := by
  refine (hasDerivAt_ofReal_mul_besselJ_mul ν k hr).congr_deriv ?_
  by_cases hk : k = 0
  · simp [hk, besselJ_zero, hν]
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr
  rw [eq_sub_of_add_eq' (besselJ_sub_one_add_besselJ_add_one ν (mul_ne_zero hk hr0))]
  field_simp
  ring

/-- The derivative of `r^{1/2} J_ν(k r)`, the kernel of the Hankel transform in its symmetric form:
for every complex order `ν`, every complex `k` and every real `r ≠ 0` it is
`((ν + 1/2) / r) r^{1/2} J_ν(k r) − k r^{1/2} J_{ν+1}(k r)`. For `r < 0` all terms vanish, since
the real square root does. -/
theorem hasDerivAt_sqrt_mul_besselJ_const_mul (ν k : ℂ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r : ℝ ↦ (√r : ℂ) * besselJ ν (k * r))
      ((ν + 1 / 2) / r * (√r * besselJ ν (k * r)) - k * (√r * besselJ (ν + 1) (k * r))) r := by
  refine ((Real.hasDerivAt_sqrt hr).ofReal_comp.mul
    (hasDerivAt_besselJ_const_mul_ofReal ν k hr)).congr_deriv ?_
  have h : ((1 / (2 * √r) : ℝ) : ℂ) = 1 / 2 / r * √r := by
    rw [one_div, mul_inv, ← Real.sqrt_div_self]
    push_cast
    ring
  rw [h]
  ring

/-- The derivative of `r^{1/2} J_ν(k r)` in terms of the order `ν − 1`: for every complex `ν` and
`k` and every real `r ≠ 0` it is
`k r^{1/2} J_{ν−1}(k r) − ((ν − 1/2) / r) r^{1/2} J_ν(k r)`. -/
theorem hasDerivAt_sqrt_mul_besselJ_const_mul' (ν k : ℂ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r : ℝ ↦ (√r : ℂ) * besselJ ν (k * r))
      (k * (√r * besselJ (ν - 1) (k * r)) - (ν - 1 / 2) / r * (√r * besselJ ν (k * r))) r := by
  refine (hasDerivAt_sqrt_mul_besselJ_const_mul ν k hr).congr_deriv ?_
  linear_combination (√r : ℂ) * two_mul_div_mul_besselJ_const_mul ν k (ofReal_ne_zero.2 hr)

/-- Product rule for a profile weighted by `J_ν(k r)`, for any complex frequency `k`. -/
theorem hasDerivAt_besselJ_const_mul_ofReal_mul (ν k : ℂ) {r : ℝ} (hr : r ≠ 0)
    {f : ℝ → ℂ} {d : ℂ} (hf : HasDerivAt f d r) :
    HasDerivAt (fun t : ℝ ↦ besselJ ν (k * t) * f t)
      (besselJ ν (k * r) * (d + ν / r * f r) - k * besselJ (ν + 1) (k * r) * f r) r := by
  refine ((hasDerivAt_besselJ_const_mul_ofReal ν k hr).mul hf).congr_deriv ?_
  ring

/-- The weighted Wronskian derivative for all complex frequencies, with the boundary term
expressed using adjacent orders so that it also applies on the branch cut. -/
theorem hasDerivAt_besselJ_wronskian (ν k : ℂ) {r : ℝ} (hr : r ≠ 0)
    {f f' f'' : ℝ → ℂ} (hf : HasDerivAt f (f' r) r) (hf' : HasDerivAt f' (f'' r) r) :
    HasDerivAt (fun t : ℝ ↦ besselJ ν (k * t) * (t * f' t - ν * f t) +
        k * t * besselJ (ν + 1) (k * t) * f t)
      ((f'' r + f' r / r - ν ^ 2 / (r : ℂ) ^ 2 * f r) * besselJ ν (k * r) * r +
        k ^ 2 * (f r * besselJ ν (k * r) * r)) r := by
  have hr0 := ofReal_ne_zero.2 hr
  have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 r := (hasDerivAt_id' (r : ℂ)).comp_ofReal
  have h := hasDerivAt_ofReal_mul_besselJ_mul (ν + 1) k hr
  rw [add_sub_cancel_right] at h
  refine ((hasDerivAt_besselJ_const_mul_ofReal_mul ν k hr ((hid.mul hf').sub (hf.const_mul ν))).add
    ((h.const_mul k).mul hf)).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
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
