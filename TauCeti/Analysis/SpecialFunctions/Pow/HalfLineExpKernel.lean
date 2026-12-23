/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.ParametricIntegral

/-!
# Half-line integrals of a power, an exponential and a shifted power

This file treats the integrals `∫₀^∞ t^s e^{−t} (t + w)^p dt` over the positive half-line, with
principal powers and `w` in the plane slit along the negative real axis, and the rescaling of the
Laplace-type integral `∫₀^∞ e^{−xt} t^a (1 + t)^c dt` into that form.

## Main results

* `TauCeti.integrableOn_cpow_mul_cexp_neg_mul_add_cpow_iff`: for `w` in the slit plane and every
  `p`, the integrand `t^s e^{−t} (t + w)^p` is integrable on `(0, ∞)` exactly when `Re s > −1`.
* `TauCeti.cpow_mul_integral_exp_neg_mul_mul_cpow_mul_one_add_cpow_Ioi`: for `x > 0`,
  `x^{a+c+1} ∫₀^∞ e^{−xt} t^a (1 + t)^c dt = ∫₀^∞ e^{−s} s^a (x + s)^c ds`.

The integrability criterion is adapted from `DLMF/ParabolicCylinder/IntegralTools.lean` of
B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open Complex MeasureTheory Set

namespace TauCeti

/-- For `w` in the slit plane and every `p`, the function `t^s e^{−t} (t + w)^p` is integrable on
`(0, ∞)` exactly when `Re s > −1`. -/
theorem integrableOn_cpow_mul_cexp_neg_mul_add_cpow_iff {s w : ℂ} (p : ℂ) (hw : w ∈ slitPlane) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ s * cexp (-t) * ((t : ℂ) + w) ^ p) (Ioi 0) ↔
      -1 < s.re := by
  refine ⟨fun h ↦ ?_, fun hs ↦ ?_⟩
  · -- Near `0` the factor `e^{−t} (t + w)^p` is continuous and has no zero.
    have hne {t : ℝ} (ht : t ∈ Icc 0 1) : (t : ℂ) + w ∈ slitPlane := by
      rw [add_comm]
      exact add_ofReal_mem_slitPlane hw ht.1
    have hcont : ContinuousOn (fun t : ℝ ↦ cexp t * ((t : ℂ) + w) ^ (-p)) (Icc 0 1) :=
      .mul (by fun_prop) (.cpow_const (f := fun t : ℝ ↦ (t : ℂ) + w) (by fun_prop) fun _ ↦ hne)
    rw [← intervalIntegral.integrableOn_Ioo_cpow_iff one_pos,
      ← integrableOn_Icc_iff_integrableOn_Ioo]
    have hF := (integrableOn_Icc_iff_integrableOn_Ioc (b := 1)).2
      (h.mono_set Ioc_subset_Ioi_self)
    refine (hF.mul_continuousOn hcont isCompact_Icc).congr_fun (fun t ht ↦ ?_) measurableSet_Icc
    have h1 : cexp (-t) * cexp t = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have h2 : ((t : ℂ) + w) ^ p * ((t : ℂ) + w) ^ (-p) = 1 := by
      rw [← cpow_add _ _ (slitPlane_ne_zero (hne ht)), add_neg_cancel, cpow_zero]
    linear_combination (t : ℂ) ^ s * ((t : ℂ) + w) ^ p * ((t : ℂ) + w) ^ (-p) * h1 +
      (t : ℂ) ^ s * h2
  · refine (integrableOn_mul_ofReal_add_cpow_iff_norm_mul_one_add_rpow
      (g := fun t ↦ (t : ℂ) ^ s * cexp (-t)) hw p).2 ⟨by fun_prop, ?_⟩
    refine (integrableOn_rpow_mul_one_add_rpow_mul_exp (σ := s.re + 1) p.re
      (by linarith) one_pos).congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, ← ofReal_neg, norm_exp_ofReal,
      add_sub_cancel_right, one_mul, mul_right_comm]

/-- For `x > 0` and all complex `a`, `c`:
`x^{a+c+1} ∫₀^∞ e^{−xt} t^a (1 + t)^c dt = ∫₀^∞ e^{−s} s^a (x + s)^c ds`. This rescales the
Laplace integral of Tricomi's function (`Complex.kummerU_eq_integral`). -/
theorem cpow_mul_integral_exp_neg_mul_mul_cpow_mul_one_add_cpow_Ioi (a c : ℂ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ (a + c + 1) *
        (∫ t : ℝ in Ioi 0, cexp (-(x * (t : ℂ))) * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ c) =
      ∫ s : ℝ in Ioi 0, cexp (-(s : ℂ)) * (s : ℂ) ^ a * ((x + s : ℝ) : ℂ) ^ c := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hxa : (x : ℂ) ^ a ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hx0)
  have hxc : (x : ℂ) ^ c ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hx0)
  have hdiv : ∀ {u : ℝ}, 0 ≤ u → ∀ e : ℂ, ((u / x : ℝ) : ℂ) ^ e = (u : ℂ) ^ e / (x : ℂ) ^ e := by
    intro u hu e
    rw [div_eq_mul_inv, ofReal_mul, ofReal_mul_cpow hu, ofReal_inv,
      inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_ne_zero.symm),
      div_eq_mul_inv]
  set G : ℝ → ℂ := fun s => cexp (-(s : ℂ)) * ((s / x : ℝ) : ℂ) ^ a * (((x + s) / x : ℝ) : ℂ) ^ c
  have hL : (∫ t : ℝ in Ioi 0, cexp (-(x * (t : ℂ))) * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ c) =
      (x : ℂ)⁻¹ * ∫ s : ℝ in Ioi 0, G s := by
    have h := integral_comp_mul_left_Ioi G 0 hx
    rw [mul_zero] at h
    rw [← ofReal_inv, ← real_smul, ← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    simp only [G]
    rw [show x * t / x = t by field_simp, show (x + x * t) / x = 1 + t by field_simp]
    push_cast
    ring
  rw [hL, ← mul_assoc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
  simp only [G]
  rw [hdiv hs.le, hdiv (by linarith), cpow_add _ _ hx0, cpow_add _ _ hx0, cpow_one]
  field_simp

end TauCeti
