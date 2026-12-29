/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.ComplexHurwitz.Continuation
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Derivatives of the Hurwitz zeta function in its complex parameter

The parameter `c` lies in the right half-plane `0 < re c`.

## Main results

* `TauCeti.analyticAt_deriv_complexHurwitzZeta_right`: the parameter derivative is entire in `s`.
* `TauCeti.hasDerivAt_complexHurwitzZeta_right`: the first parameter derivative for `s ≠ 0`.
* `TauCeti.hasDerivAt_deriv_complexHurwitzZeta_right`: the second parameter derivative for `s ≠ -1`.

## References

* [NIST DLMF, §25.11](https://dlmf.nist.gov/25.11), equation (25.11.17).
-/

public section

open Complex Filter Set Topology

namespace TauCeti

/-- The parameter derivative is the partial differential of the part with the pole removed. -/
private theorem hasDerivAt_complexHurwitzZeta_right_fderiv (s : ℂ) {c : ℂ} (hc : 0 < c.re) :
    HasDerivAt (complexHurwitzZeta s)
      (fderiv ℂ (fun p : ℂ × ℂ ↦ complexHurwitzZeta p.1 p.2 - (Gamma p.1)⁻¹ / (p.1 - 1))
        (s, c) (0, 1)) c := by
  have hd := (analyticOnNhd_complexHurwitzZeta_sub_inv_Gamma_div (s, c) hc).differentiableAt
  have hline := (hasDerivAt_const c s).prodMk (hasDerivAt_id c)
  simpa only [Function.comp_def, sub_add_cancel] using
    (hd.hasFDerivAt.comp_hasDerivAt c hline).add_const ((Gamma s)⁻¹ / (s - 1))

/-- For `0 < re c`, the derivative in `c` of the continued Hurwitz zeta function is entire in
`s`, because its polar part is independent of `c`. -/
theorem analyticAt_deriv_complexHurwitzZeta_right (s : ℂ) {c : ℂ} (hc : 0 < c.re) :
    AnalyticAt ℂ (fun w : ℂ ↦ deriv (complexHurwitzZeta w) c) s := by
  have h := (analyticOnNhd_complexHurwitzZeta_sub_inv_Gamma_div (s, c) hc).fderiv
  have hpartial := h.comp (f := fun w : ℂ ↦ (w, c)) (x := s)
    (analyticAt_id.prod analyticAt_const)
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
    ← (hasDerivAt_complexHurwitzZeta_right_fderiv _ hc).deriv] using
    ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : ℂ × ℂ)).analyticAt _).comp hpartial

/-- For `s ≠ 0` and `0 < re c`, the derivative in `c` is `-s * ζ_H(s + 1, c)`. At `s = 1` this
differentiates the regularized value in the parameter. -/
theorem hasDerivAt_complexHurwitzZeta_right {s c : ℂ} (hs : s ≠ 0) (hc : 0 < c.re) :
    HasDerivAt (complexHurwitzZeta s) (-s * complexHurwitzZeta (s + 1) c) c := by
  have hl : AnalyticOnNhd ℂ (fun w : ℂ ↦ deriv (complexHurwitzZeta w) c) {0}ᶜ :=
    fun w _ ↦ analyticAt_deriv_complexHurwitzZeta_right w hc
  have hr : AnalyticOnNhd ℂ (fun w : ℂ ↦ -w * complexHurwitzZeta (w + 1) c) {0}ᶜ := by
    intro w hw
    have hw' : w + 1 ≠ 1 := fun h ↦ hw (add_eq_right.mp h)
    exact analyticAt_id.neg.mul <|
      (analyticOnNhd_complexHurwitzZeta_left hc _ hw').comp (f := fun z : ℂ ↦ z + 1)
        (x := w) (analyticAt_id.add analyticAt_const)
  have heq : deriv (complexHurwitzZeta s) c = -s * complexHurwitzZeta (s + 1) c := by
    refine hl.eqOn_of_preconnected_of_eventuallyEq hr
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ)).isPreconnected
      (by norm_num : (2 : ℂ) ∈ ({0}ᶜ : Set ℂ)) ?_ hs
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {w : ℂ | 1 < w.re})] with w hw
    have hw' : 1 < (w + 1).re := by simp only [add_re, one_re]; linarith
    rw [complexHurwitzZeta_eq_complexHurwitzSeries hw' hc]
    have hcslit := mem_slitPlane_iff.mpr (Or.inl hc)
    refine ((hasDerivAt_complexHurwitzSeries_right hw hcslit).congr_of_eventuallyEq ?_).deriv
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show c ∈ {z : ℂ | 0 < z.re} from hc)] with z hz
    exact complexHurwitzZeta_eq_complexHurwitzSeries hw hz
  rw [← heq]
  exact (hasDerivAt_complexHurwitzZeta_right_fderiv s hc).differentiableAt.hasDerivAt

/-- For `s ≠ -1` and `0 < re c`, the second derivative in the parameter is
`s * (s + 1) * ζ_H(s + 2, c)`. -/
theorem hasDerivAt_deriv_complexHurwitzZeta_right {s c : ℂ} (hs : s ≠ -1) (hc : 0 < c.re) :
    HasDerivAt (fun w ↦ deriv (complexHurwitzZeta s) w)
      (s * (s + 1) * complexHurwitzZeta (s + 2) c) c := by
  by_cases hs0 : s = 0
  · subst s
    simp only [zero_mul]
    refine (hasDerivAt_const c (-1 : ℂ)).congr_of_eventuallyEq ?_
    refine Eventually.of_forall fun w ↦ ?_
    exact (hasDerivAt_complexHurwitzZeta_zero_left w).deriv
  · have hs' : s + 1 ≠ 0 := fun h ↦ hs (eq_neg_of_add_eq_zero_left h)
    have hd := (hasDerivAt_complexHurwitzZeta_right hs' hc).const_mul (-s)
    rw [add_assoc, one_add_one_eq_two, ← mul_assoc, neg_mul_neg] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show c ∈ {w : ℂ | 0 < w.re} from hc)] with w hw
    exact (hasDerivAt_complexHurwitzZeta_right hs0 hw).deriv

end TauCeti
