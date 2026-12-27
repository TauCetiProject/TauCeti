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
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic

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

private theorem comp_const_mul_ofReal {F : ℂ → ℂ} {F' k : ℂ} {r : ℝ}
    (h : HasDerivAt F F' (k * r)) :
    HasDerivAt (fun t : ℝ ↦ F (k * t)) (F' * k) r :=
  (h.comp (r : ℂ) (hasDerivAt_const_mul k)).comp_ofReal

/-- **The derivative of the Hankel kernel**: for every complex order `ν`, every real `k` and every
real `r ≠ 0`, the derivative of `r J_ν(k r)` is `(1 − ν) J_ν(k r) + k r J_{ν−1}(k r)`. -/
theorem hasDerivAt_ofReal_mul_besselJ_mul (ν : ℂ) (k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r : ℝ ↦ (r : ℂ) * besselJ ν (k * r))
      ((1 - ν) * besselJ ν (k * r) + k * r * besselJ (ν - 1) (k * r)) r := by
  refine ((hasDerivAt_id' (r : ℂ)).comp_ofReal.mul
    (hasDerivAt_besselJ_const_mul_ofReal' ν k hr)).congr_deriv ?_
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr
  field_simp
  ring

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
  have hid : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 r := (hasDerivAt_id' (r : ℂ)).comp_ofReal
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr
  rcases hkr.eq_or_lt with hkr | hkr
  · -- For `k = 0` the boundary term is `r f'(r) J_ν(0)`, and `J_ν(0) = 0` unless `ν = 0`.
    obtain rfl : k = 0 := (mul_eq_zero.1 hkr.symm).resolve_right hr
    rcases eq_or_ne ν 0 with rfl | hν
    · refine ((hid.mul (hf'.mul_const (besselJ 0 0))).congr_deriv ?_).congr_of_eventuallyEq
        (.of_forall fun t ↦ by simp)
      simp only [ofReal_zero, zero_mul]
      field_simp
      ring
    · simpa [besselJ_zero, hν] using hasDerivAt_const r (0 : ℂ)
  have hz := ofReal_mul_ofReal_mem_slitPlane hkr
  have ha := analyticAt_besselJ ν hz
  have hJ := comp_const_mul_ofReal ha.differentiableAt.hasDerivAt
  have hD2 := comp_const_mul_ofReal ha.deriv.differentiableAt.hasDerivAt
  have h := hid.mul ((hf'.mul hJ).sub (((hf.const_mul (k : ℂ))).mul hD2))
  refine h.congr_deriv ?_
  -- `deriv^[2] (besselJ ν)` unfolds by definition to `deriv (deriv (besselJ ν))`.
  have hode : ((k : ℂ) * r) ^ 2 * deriv (deriv (besselJ ν)) (k * r) +
      (k * r) * deriv (besselJ ν) (k * r) + ((k * r) ^ 2 - ν ^ 2) * besselJ ν (k * r) = 0 :=
    besselJ_ode ν hz
  simp only [Pi.mul_apply, Pi.sub_apply]
  field_simp
  linear_combination (-(f r)) * hode

end Complex
