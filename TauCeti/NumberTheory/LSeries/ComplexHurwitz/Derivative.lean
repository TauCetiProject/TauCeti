/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.ComplexHurwitz.Continuation
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Analytic.IteratedDeriv

/-!
# Derivatives of the Hurwitz zeta function in its complex parameter

Write `ζ_H(s, c)` for the continued function `TauCeti.complexHurwitzZeta`, with the
parameter `c` in the right half-plane `0 < re c`. Differentiating in `c` raises the order.
The derivative is entire in `s` because the polar part is independent of `c`, so the
identities from the convergent series extend by analytic continuation. Together these
facts are used in Lerch's formula, which compares `∂_s ζ_H(0, c)` with `log Γ(c)`.

## Main results

* `TauCeti.analyticAt_deriv_complexHurwitzZeta_right`: the parameter derivative is entire in `s`.
* `TauCeti.hasDerivAt_complexHurwitzZeta_right`: `∂_c ζ_H(s, c) = -s ζ_H(s + 1, c)` for `s ≠ 0`.
* `TauCeti.hasDerivAt_deriv_complexHurwitzZeta_right`:
  `∂_c² ζ_H(s, c) = s (s + 1) ζ_H(s + 2, c)` for `s ≠ -1`.

## References

* [NIST DLMF, §25.11](https://dlmf.nist.gov/25.11), equation (25.11.17).
-/

public section

open Complex Filter Set Topology

namespace TauCeti

/-- For `0 < re c`, the derivative in `c` of the continued Hurwitz zeta function is entire in
`s`, because its polar part is independent of `c`. -/
theorem analyticAt_deriv_complexHurwitzZeta_right (s : ℂ) {c : ℂ} (hc : 0 < c.re) :
    AnalyticAt ℂ (fun w : ℂ ↦ deriv (complexHurwitzZeta w) c) s := by
  have h := (analyticOnNhd_complexHurwitzZeta_sub_inv_Gamma_div (s, c) hc).deriv_snd
  simpa only [Function.comp_def, deriv_sub_const] using
    h.comp (f := fun w : ℂ ↦ (w, c)) (x := s) (analyticAt_id.prod analyticAt_const)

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
  have hd := (analyticOnNhd_complexHurwitzZeta_sub_inv_Gamma_div (s, c) hc).curry_right
  simpa only [sub_add_cancel, deriv_sub_const] using
    hd.differentiableAt.hasDerivAt.add_const ((Gamma s)⁻¹ / (s - 1))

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
