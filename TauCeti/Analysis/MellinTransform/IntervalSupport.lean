/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MellinTransform.Basic
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.Algebra.Notation.Support
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Mellin bounds for functions supported on a positive interval

For a function supported on a multiplicative interval of logarithmic length `a`, the
pointwise squared norm of its transform on the critical line is at most `a` times the
total energy. The same argument at `0` and `1` bounds the pole terms in Weil's formula.

A function vanishing outside `[b, c]`, `0 < b`, has an entire Mellin transform
(`TauCeti.differentiable_mellin_of_support_subset_Icc`), and if it is integrable for `dt / t` its
Mellin transform converges at every exponent
(`TauCeti.mellinConvergent_of_support_subset_Icc_of_integrable_multHaar`).
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E} {b c : ℝ}

/-- A function vanishing outside `[b, c]`, `0 < b`, and integrable for `dt / t` is Mellin
convergent at every exponent. -/
theorem mellinConvergent_of_support_subset_Icc_of_integrable_multHaar (hb : 0 < b)
    (hs : Function.support f ⊆ Icc b c) (hi : Integrable f multHaar) (s : ℂ) :
    MellinConvergent f s :=
  (integrable_multHaar_cpow_smul_iff.1 (by simpa using hi) :
    MellinConvergent f 0).of_support_inter_Ioi_subset_Icc hb (inter_subset_left.trans hs) s

/-- The Mellin transform of a function vanishing outside `[b, c]`, `0 < b`, is entire. -/
theorem differentiable_mellin_of_support_subset_Icc (hb : 0 < b)
    (hs : Function.support f ⊆ Icc b c) : Differentiable ℂ (mellin f) := by
  have hts : tsupport f ⊆ Icc b c := closure_minimal hs isClosed_Icc
  refine IsCompact.differentiable_mellin_of_tsupport_inter_Ioi ?_
  rw [inter_eq_left.2 (hts.trans fun t ht ↦ hb.trans_le ht.1)]
  exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) hts

/-- Cauchy–Schwarz bound for the Mellin transform of a function supported in `[b,c]`
on the positive half-line. The constant is the squared norm of the Mellin kernel there. -/
theorem norm_mellin_sq_le_of_support_subset_Icc (hb : 0 < b)
    (hf : MemLp f 2 (volume.restrict (Icc b c))) (hs : Function.support f ⊆ Icc b c) (s : ℂ) :
    ‖mellin f s‖ ^ 2 ≤ (∫ t in Icc b c, t ^ (2 * (s.re - 1))) * ∫ t, ‖f t‖ ^ 2 := by
  have hsub : Icc b c ⊆ Ioi 0 := fun t ht ↦ hb.trans_le ht.1
  have hK : ContinuousOn (fun t : ℝ ↦ t ^ (s.re - 1)) (Icc b c) :=
    continuousOn_id.rpow_const fun t ht ↦ Or.inl (hb.trans_le ht.1).ne'
  have hK₂ : MemLp (fun t : ℝ ↦ t ^ (s.re - 1)) 2 (volume.restrict (Icc b c)) :=
    hK.memLp_restrict_Icc 2
  have h := norm_mellin_indicator_le_integral_rpow_mul_norm f measurableSet_Icc hsub s
  rw [indicator_eq_self.mpr hs] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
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
  rcases Function.eq_zero_or_le_of_support_subset_Icc hs with rfl | hbc
  · simp [mellin]
  refine (norm_mellin_sq_le_of_support_subset_Icc hb hf hs _).trans_eq ?_
  have he : 2 * ((1 / 2 + v * Complex.I).re - 1) = -1 := by norm_num
  have hinv : ∫ t in Icc b (b * Real.exp a), t⁻¹ = a := by
    rw [intervalIntegral.integral_Icc_eq_intervalIntegral hbc, integral_inv_of_pos hb
      (by positivity)]
    simp [mul_div_cancel_left₀ _ hb.ne']
  simp_rw [he, Real.rpow_neg_one, hinv]

/-- The product at the two poles of the completed zeta function is controlled by the
relative length of the support interval, uniformly under dilation. -/
theorem norm_mellin_zero_mul_norm_mellin_one_le (hb : 0 < b)
    (hf : MemLp f 2 (volume.restrict (Icc b c))) (hs : Function.support f ⊆ Icc b c) :
    ‖mellin f 0‖ * ‖mellin f 1‖ ≤ (c - b) / b * ∫ t, ‖f t‖ ^ 2 := by
  rcases Function.eq_zero_or_le_of_support_subset_Icc hs with rfl | hbc
  · simp [mellin]
  have hc := hb.trans_le hbc
  have hE : 0 ≤ ∫ t, ‖f t‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hinv : ∫ t in Icc b c, t ^ (-2 : ℝ) = b⁻¹ - c⁻¹ := by
    rw [intervalIntegral.integral_Icc_eq_intervalIntegral hbc,
      integral_rpow (.inr ⟨by norm_num, notMem_uIcc_of_lt hb hc⟩)]
    norm_num [Real.rpow_neg_one, div_neg, neg_sub]
  have hconst : ∫ _t in Icc b c, (1 : ℝ) = c - b := by
    rw [intervalIntegral.integral_Icc_eq_intervalIntegral hbc]
    simp
  have h₀ : ‖mellin f 0‖ ^ 2 ≤ (b⁻¹ - c⁻¹) * ∫ t, ‖f t‖ ^ 2 := by
    have he : 2 * ((0 : ℂ).re - 1) = -2 := by norm_num
    simpa only [he, hinv] using norm_mellin_sq_le_of_support_subset_Icc hb hf hs 0
  have h₁ : ‖mellin f 1‖ ^ 2 ≤ (c - b) * ∫ t, ‖f t‖ ^ 2 := by
    have he : 2 * ((1 : ℂ).re - 1) = 0 := by norm_num
    simpa only [he, Real.rpow_zero, hconst] using norm_mellin_sq_le_of_support_subset_Icc hb hf hs 1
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

end TauCeti
