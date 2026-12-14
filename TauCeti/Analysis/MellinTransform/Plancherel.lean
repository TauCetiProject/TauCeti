/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.Decay
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Mellin energy on the critical line

The measure `dt` on the positive half-line corresponds under the Mellin transform to
`dv / (2π)` on `s = 1/2 + iv`. This is the normalization of Mathlib's `mellin_eq_fourier`
and `MeasureTheory.Integrable.eLpNorm_fourier_two_eq` in logarithmic coordinates.

For a function supported on a multiplicative interval of logarithmic length `a`, the
pointwise squared norm of its transform on this line is at most `a` times the total
energy. Together these estimates control the fraction of energy in any frequency band.
The same Cauchy–Schwarz argument at `0` and `1` bounds the pole terms in Weil's formula.
-/

public section

open MeasureTheory Set
open scoped FourierTransform Real

namespace TauCeti

section Plancherel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {f : ℝ → E}

/-- **Mellin Plancherel identity.** For a square-integrable function on the positive
half-line with absolutely convergent Mellin transform at `1/2`, the integral of the
squared norm along `Re s = 1/2` is `2π` times the original squared norm. -/
theorem integral_norm_mellin_one_half_add_mul_I_sq (hf : MemLp f 2 (volume.restrict (Ioi 0)))
    (hm : MellinConvergent f (1 / 2)) :
    ∫ v : ℝ, ‖mellin f (1 / 2 + v * Complex.I)‖ ^ 2 =
      2 * π * ∫ t in Ioi 0, ‖f t‖ ^ 2 := by
  let F (u : ℝ) := Real.exp (-(1 / 2) * u) • f (Real.exp (-u))
  have hF : Integrable F := by
    rw [mellinConvergent_iff_integrable_exp_smul] at hm
    simpa only [F, ← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.coe_smul] using hm
  have hsq (u : ℝ) :
      ‖Real.exp (-(1 / 2) * u) • f (Real.exp (-u))‖ ^ 2 =
        Real.exp (-u) • ‖f (Real.exp (-u))‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, sq, ← Real.exp_add,
      smul_eq_mul]
    ring_nf
  have hF₂ : MemLp F 2 := by
    rw [memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable]
    simp_rw [F, hsq]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable
      ((integrable_comp_exp (fun t ↦ ‖f t‖ ^ 2)).mpr hf.norm.integrable_sq)
  have heq (v : ℝ) : mellin f (1 / 2 + v * Complex.I) = 𝓕 F (v / (2 * π)) := by
    rw [mellin_eq_fourier]
    norm_num [F, Complex.div_ofNat_re, Complex.div_ofNat_im]
  simp_rw [heq]
  rw [Measure.integral_comp_div (fun v ↦ ‖𝓕 F v‖ ^ 2), abs_of_pos (by positivity : 0 < 2 * π),
    smul_eq_mul, integral_norm_sq_eq_toReal_eLpNorm_sq hF.continuous_fourier.aestronglyMeasurable,
    hF.eLpNorm_fourier_two_eq hF₂, ← integral_norm_sq_eq_toReal_eLpNorm_sq hF.aestronglyMeasurable]
  simp_rw [F, hsq]
  rw [integral_neg_eq_self (fun u ↦ Real.exp u • ‖f (Real.exp u)‖ ^ 2),
    integral_comp_exp (fun t ↦ ‖f t‖ ^ 2)]

end Plancherel

/-- For a `C¹` function with compact positive closed support, the energy on any
vertical line is integrable with weight `(1 + |v|)^r` for every `r < 1`. This includes
weights dominating logarithmic growth. -/
theorem integrable_one_add_abs_rpow_mul_norm_mellin_sq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E}
    (hf : ContDiffOn ℝ 1 f (Ioi 0)) (hc : IsCompact (tsupport f ∩ Ioi 0))
    (σ : ℝ) {r : ℝ} (hr : r < 1) :
    Integrable fun v : ℝ ↦ (1 + |v|) ^ r * ‖mellin f (σ + v * Complex.I)‖ ^ 2 := by
  obtain ⟨B, -, hB⟩ := exists_one_add_abs_im_pow_mul_norm_mellin_le hf hc
    (isCompact_singleton (x := σ))
  have hi : Integrable (fun v : ℝ ↦ (1 + ‖v‖) ^ (-(2 - r))) :=
    integrable_one_add_norm (by norm_num; linarith)
  have hm := hc.differentiable_mellin_of_tsupport_inter_Ioi.continuous
  have hw : Continuous fun v : ℝ ↦ (1 + |v|) ^ r :=
    (by fun_prop : Continuous fun v : ℝ ↦ 1 + |v|).rpow_const fun _ ↦ Or.inl (by positivity)
  have hmc : Continuous fun v : ℝ ↦ mellin f (σ + v * Complex.I) := hm.comp (by fun_prop)
  refine (hi.const_mul (B ^ 2)).mono' (hw.mul (hmc.norm.pow 2)).aestronglyMeasurable
    (ae_of_all _ fun v ↦ ?_)
  have hv : (1 + |v|) * ‖mellin f (σ + v * Complex.I)‖ ≤ B := by
    simpa using hB (σ + v * Complex.I) (by simp)
  have hp : 0 < 1 + |v| := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, neg_sub, Real.rpow_sub hp,
    Real.rpow_two, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ = ((1 + |v|) * ‖mellin f (σ + v * Complex.I)‖) ^ 2 * (1 + |v|) ^ r := by ring
    _ ≤ _ := by gcongr

section Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E} {b c : ℝ}

/-- Cauchy–Schwarz bound for the Mellin transform of a function supported in `[b,c]`
on the positive half-line. The constant is the squared norm of the Mellin kernel there. -/
theorem norm_mellin_sq_le_of_support_subset_Icc (hb : 0 < b)
    (hf : MemLp f 2 (volume.restrict (Icc b c))) (hs : Function.support f ⊆ Icc b c) (s : ℂ) :
    ‖mellin f s‖ ^ 2 ≤ (∫ t in Icc b c, t ^ (2 * (s.re - 1))) * ∫ t, ‖f t‖ ^ 2 := by
  have hsub : Icc b c ⊆ Ioi 0 := fun t ht ↦ hb.trans_le ht.1
  have hK : ContinuousOn (fun t : ℝ ↦ t ^ (s.re - 1)) (Icc b c) :=
    continuousOn_id.rpow_const fun t ht ↦ Or.inl (hb.trans_le ht.1).ne'
  have hK₂ : MemLp (fun t : ℝ ↦ t ^ (s.re - 1)) 2 (volume.restrict (Icc b c)) :=
    hK.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc Subset.rfl 2
  have hi : (Icc b c).indicator f = f := indicator_eq_self.mpr hs
  rw [← hi, mellin_indicator_of_subset_Ioi _ measurableSet_Icc hsub, hi]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans ?_
  have heq : (∫ t in Icc b c, ‖(t : ℂ) ^ (s - 1) • f t‖) =
      ∫ t in Icc b c, t ^ (s.re - 1) * ‖f t‖ := by
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos (hb.trans_le ht.1),
      Complex.sub_re, Complex.one_re]
  rw [heq]
  refine (sq_integral_mul_le_integral_sq_mul_integral_sq hK₂ hf.norm).trans_eq ?_
  congr 1
  · refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    rw [two_mul, Real.rpow_add (hb.trans_le ht.1), sq]
  · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      simp [Function.notMem_support.mp (mt (@hs t) ht)]

/-- On the critical line, the Cauchy–Schwarz constant is the logarithmic length
of the support interval. -/
theorem norm_mellin_one_half_add_mul_I_sq_le {a : ℝ} (hb : 0 < b)
    (hf : MemLp f 2 (volume.restrict (Icc b (b * Real.exp a))))
    (hs : Function.support f ⊆ Icc b (b * Real.exp a)) (v : ℝ) :
    ‖mellin f (1 / 2 + v * Complex.I)‖ ^ 2 ≤ a * ∫ t, ‖f t‖ ^ 2 := by
  rcases eq_or_ne f 0 with rfl | hne
  · simp [mellin]
  have hbc := nonempty_Icc.mp ((Function.support_nonempty_iff.mpr hne).mono hs)
  refine (norm_mellin_sq_le_of_support_subset_Icc hb hf hs _).trans_eq ?_
  have he : 2 * ((1 / 2 + v * Complex.I).re - 1) = -1 := by norm_num
  simp_rw [he, Real.rpow_neg_one]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hbc,
    integral_inv_of_pos hb (by positivity), mul_div_cancel_left₀ _ hb.ne', Real.log_exp]

/-- The product at the two poles of the completed zeta function is controlled by the
relative length of the support interval, uniformly under dilation. -/
theorem norm_mellin_zero_mul_norm_mellin_one_le (hb : 0 < b)
    (hf : MemLp f 2 (volume.restrict (Icc b c))) (hs : Function.support f ⊆ Icc b c) :
    ‖mellin f 0‖ * ‖mellin f 1‖ ≤ (c - b) / b * ∫ t, ‖f t‖ ^ 2 := by
  rcases eq_or_ne f 0 with rfl | hne
  · simp [mellin]
  have hbc := nonempty_Icc.mp ((Function.support_nonempty_iff.mpr hne).mono hs)
  have hc := hb.trans_le hbc
  have hE : 0 ≤ ∫ t, ‖f t‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have h₀ := norm_mellin_sq_le_of_support_subset_Icc hb hf hs 0
  have h₁ := norm_mellin_sq_le_of_support_subset_Icc hb hf hs 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hbc,
    integral_rpow (.inr ⟨by norm_num, notMem_uIcc_of_lt hb hc⟩)] at h₀
  norm_num [Real.rpow_neg_one, div_neg, neg_sub] at h₀
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hbc] at h₁
  simp only [Complex.one_re, sub_self, mul_zero, Real.rpow_zero, intervalIntegral.integral_const,
    smul_eq_mul, mul_one] at h₁
  apply le_of_sq_le_sq _ (mul_nonneg (div_nonneg (sub_nonneg.mpr hbc) hb.le) hE)
  rw [mul_pow]
  refine (mul_le_mul h₀ h₁ (sq_nonneg _) ((sq_nonneg _).trans h₀)).trans ?_
  have h : b⁻¹ - c⁻¹ ≤ (c - b) / b ^ 2 := by
    field_simp
    nlinarith [sq_nonneg (c - b)]
  calc
    _ ≤ ((c - b) / b ^ 2 * (∫ t, ‖f t‖ ^ 2)) * ((c - b) * ∫ t, ‖f t‖ ^ 2) := by
      gcongr ?_ * _ * _
    _ = _ := by ring

end Interval

end TauCeti
