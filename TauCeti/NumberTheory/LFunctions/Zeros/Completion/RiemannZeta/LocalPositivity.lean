/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MellinTransform.IntervalSupport
public import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic
import TauCeti.Analysis.MellinTransform.Decay
import TauCeti.Analysis.MellinTransform.Plancherel
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.Analysis.SpecialFunctions.Integrals.Log.LowerBound
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

/-!
# The critical-line estimate for local positivity of Weil's form

For `g` of class `C¹` on `(0,∞)` and supported in `[b, b exp a]` with `b > 0`, the critical-line
expression in Bombieri's formula (12.3) consists of two pole terms, a multiple of the energy
`E = ∫ ‖g‖²`, and the integral of `Re ψ(1/4 + iv/2)` against the Mellin energy density
`‖𝓜g(1/2 + iv)‖² / (2π)`. Here `ψ` is the digamma function. When
`0 < a ≤ log 2` their sum is at least `(log (1/a) - C) E` for an absolute constant `C`. The estimate
concerns this expression itself. Identifying it with the sum over the zeros requires
the explicit formula.

The argument uses the critical-line weights of Bombieri, §12, with a different estimate
at low frequencies. By Mellin Plancherel and Cauchy–Schwarz the unnormalized density
has mass `2π E` and is bounded by `a E`. The integral of `log |v|` against this density
is at least `log (1/a) · 2π E - 2 E`. Only `|v| ≤ 1/a` contributes to the deficit below
`log (1/a)`, and integrating the difference there gives the error bound `2 E`.
Thus no iterated logarithm is needed in the lower bound.

## References

* E. Bombieri, *Remarks on Weil's quadratic functional in the theory of prime numbers, I*,
  Rend. Mat. Acc. Lincei s. 9 v. 11 (2000), §12, (12.3)–(12.9), pp. 226–227.
-/

public section

open Complex ComplexConjugate MeasureTheory Set
open scoped Real

namespace TauCeti.LFunctions

variable {g : ℝ → ℂ} {a b : ℝ}

/-- The digamma weight in the critical-line expression for Weil's form is absolutely
integrable against the Mellin energy of a compactly supported `C¹` test on `(0,∞)`. -/
theorem _root_.ContDiffOn.integrable_re_digamma_mul_norm_mellin_sq
    (hg : ContDiffOn ℝ 1 g (Ioi 0))
    (hc : IsCompact (tsupport g ∩ Ioi 0)) :
    Integrable fun v : ℝ ↦ (digamma (1 / 4 + v / 2 * I)).re *
      ‖mellin g (1 / 2 + v * I)‖ ^ 2 := by
  obtain ⟨C, hC, hψ⟩ := exists_norm_digamma_le_log (a := 1 / 4) (b := 1 / 4) (by norm_num)
  have hi := hg.integrable_one_add_abs_rpow_mul_norm_mellin_sq hc (1 / 2)
    (r := 1 / 2) (by norm_num)
  push_cast at hi
  have hd : Continuous fun v : ℝ ↦ digamma (1 / 4 + v / 2 * I) := by
    have h := continuous_digamma_ofReal_add_mul_I (σ := 1 / 4) (by norm_num)
    simpa [Function.comp_def] using h.comp (by fun_prop : Continuous fun v : ℝ ↦ v / 2)
  have hm : Continuous fun v : ℝ ↦ mellin g (1 / 2 + v * I) :=
    hc.differentiable_mellin_of_tsupport_inter_Ioi.continuous.comp (by fun_prop)
  refine (hi.const_mul (2 * C)).mono' (by fun_prop) (ae_of_all _ fun v ↦ ?_)
  have hv := hψ (1 / 4 + v / 2 * I) (by norm_num)
  have hl : Real.log (|v| / 2 + 2) ≤ 2 * (1 + |v|) ^ (1 / 2 : ℝ) := by
    have h := Real.log_add_one_le_rpow_div (by positivity : 0 ≤ 1 + |v|)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    refine (Real.log_le_log (by positivity) (by linarith [abs_nonneg v] :
      |v| / 2 + 2 ≤ 1 + |v| + 1)).trans ?_
    linarith
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((abs_re_le_norm _).trans (hv.trans ?_)) (sq_nonneg _)
  rw [mul_comm 2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  simpa [abs_div] using hl

/-- On the critical line the gamma factor samples the digamma function at half
the height. Its real part lies above `log |v|` up to a uniform additive constant. -/
private theorem log_abs_sub_le_re_digamma_one_fourth_add_mul_I :
    ∀ᵐ v : ℝ, Real.log |v| - (Real.log 2 + 20) ≤ (digamma (1 / 4 + v / 2 * I)).re := by
  filter_upwards [volume.ae_ne (0 : ℝ)] with v hv
  have h := log_abs_im_sub_le_re_digamma (z := 1 / 4 + v / 2 * I) (by norm_num)
    (by simp [hv])
  norm_num [abs_div, Real.log_div (abs_ne_zero.mpr hv) two_ne_zero] at h
  rw [Real.log_abs]
  linarith

/-- If `g` is supported in an interval of logarithmic length `a`, its normalized digamma
integral over all real frequencies is at least `(log (1/a) - C) ∫ ‖g‖²`. The constant is
independent of the location and length of the support interval. -/
theorem integral_re_digamma_mul_norm_mellin_sq_ge (ha : 0 < a) (hb : 0 < b)
    (hg : ContDiffOn ℝ 1 g (Ioi 0)) (hs : tsupport g ⊆ Icc b (b * Real.exp a)) :
    (Real.log (1 / a) - (Real.log 2 + 20 + 1 / π)) * (∫ t, ‖g t‖ ^ 2) ≤
      1 / (2 * π) * ∫ v : ℝ, (digamma (1 / 4 + v / 2 * I)).re *
        ‖mellin g (1 / 2 + v * I)‖ ^ 2 := by
  have hsub : Icc b (b * Real.exp a) ⊆ Ioi 0 := Icc_subset_Ici_self.trans (Ici_subset_Ioi.mpr hb)
  have hpos : tsupport g ⊆ Ioi 0 := hs.trans hsub
  have hgc : HasCompactSupport g := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs
  have hc : IsCompact (tsupport g ∩ Ioi 0) := by
    rw [inter_eq_self_of_subset_left hpos]
    exact hgc
  have hm : MellinConvergent g (1 / 2) :=
    LocallyIntegrableOn.mellinConvergent_of_isCompact_tsupport_inter_Ioi
      (hg.continuousOn.locallyIntegrableOn measurableSet_Ioi) hc _
  have h₂ : MemLp g 2 (volume.restrict (Icc b (b * Real.exp a))) :=
    (hg.continuousOn.mono hsub).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Icc Subset.rfl 2
  have hg₂ := (h₂.of_restrict_of_support_subset measurableSet_Icc.nullMeasurableSet
    (subset_closure.trans hs)).restrict (Ioi 0)
  have hmass := hg₂.integral_norm_mellin_one_half_add_mul_I_sq hm
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht ↦ by
    simp [image_eq_zero_of_notMem_tsupport (mt (@hpos t) ht)])] at hmass
  have hi := (hg₂.memLp_mellin_one_half_add_mul_I hm).integrable_norm_pow two_ne_zero
  have hbound := norm_mellin_one_half_add_mul_I_sq_le hb h₂ (subset_closure.trans hs)
  have h := log_sub_mul_integral_sub_le_integral_mul (one_div_pos.mpr ha)
    log_abs_sub_le_re_digamma_one_fourth_add_mul_I
    (ae_of_all _ fun v ↦ ⟨sq_nonneg _, hbound v⟩) hi
    (hg.integrable_re_digamma_mul_norm_mellin_sq hc)
  rw [hmass] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / (2 * π)))
  apply le_of_eq
  field_simp
  ring

/-- **Local lower bound for the pole and archimedean terms** in Bombieri's (12.3).
For logarithmic support length at most `log 2`, the pole terms cost at most twice the
energy, leaving the leading `log (1/a)` of the digamma integral unchanged. -/
theorem log_sub_mul_integral_norm_sq_le_pole_add_archimedean (ha : 0 < a)
    (ha₂ : a ≤ Real.log 2) (hb : 0 < b) (hg : ContDiffOn ℝ 1 g (Ioi 0))
    (hs : tsupport g ⊆ Icc b (b * Real.exp a)) :
    (Real.log (1 / a) - (Real.log 2 + 22 + 1 / π + Real.log π)) * (∫ t, ‖g t‖ ^ 2) ≤
      (mellin g 0 * conj (mellin g 1) + mellin g 1 * conj (mellin g 0)).re -
        Real.log π * (∫ t, ‖g t‖ ^ 2) +
        1 / (2 * π) * ∫ v : ℝ, (digamma (1 / 4 + v / 2 * I)).re *
          ‖mellin g (1 / 2 + v * I)‖ ^ 2 := by
  have hsub : Icc b (b * Real.exp a) ⊆ Ioi 0 := Icc_subset_Ici_self.trans (Ici_subset_Ioi.mpr hb)
  have h₂ : MemLp g 2 (volume.restrict (Icc b (b * Real.exp a))) :=
    (hg.continuousOn.mono hsub).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Icc Subset.rfl 2
  have hmul : ‖mellin g 0‖ * ‖mellin g 1‖ ≤ ∫ t, ‖g t‖ ^ 2 := by
    refine (norm_mellin_zero_mul_norm_mellin_one_le hb h₂ (subset_closure.trans hs)).trans ?_
    refine mul_le_of_le_one_left (integral_nonneg fun _ ↦ sq_nonneg _) ?_
    rw [div_le_iff₀ hb]
    have h := Real.exp_le_exp.mpr ha₂
    rw [Real.exp_log (by norm_num)] at h
    nlinarith
  have hpole := neg_le_of_abs_le (abs_re_le_norm
    (mellin g 0 * conj (mellin g 1) + mellin g 1 * conj (mellin g 0)) |>.trans
    (norm_add_le _ _))
  simp only [norm_mul, norm_conj, mul_comm ‖mellin g 1‖] at hpole
  linarith only [hmul, hpole, integral_re_digamma_mul_norm_mellin_sq_ge ha hb hg hs]

end TauCeti.LFunctions
