/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Integrability of the gas kernel against a decaying test

On compact sets, use translation invariance and local integrability at the pole.
At infinity a moment of order strictly greater than `-s` controls all translates
by points in the support of the source, including in the logarithmic case.
-/

@[expose] public section
noncomputable section

open MeasureTheory Module Set Metric

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] {s : ℝ}

/-- Real representative of the base potential, defined by the Bochner integral. -/
def gasKernelPotential [MeasurableSpace E] (s : ℝ) (μ : Measure E) (x : E) : ℝ :=
  ∫ a, (gasKernel s (x - a)).toReal ∂μ

/-- The real representative of the logarithmic kernel, including its value at zero. -/
@[simp] theorem gasKernel_zero_toReal (x : E) :
    (gasKernel 0 x).toReal = -Real.log ‖x‖ := by
  by_cases hx : x = 0 <;> simp [hx]

/-- The real representative of the power kernel at every point. -/
theorem gasKernel_toReal_of_ne_zero (hs : s ≠ 0) (x : E) :
    (gasKernel s x).toReal = ‖x‖ ^ (-s) / s := by
  by_cases hx : x = 0
  · rcases lt_or_ge s 0 with hn | hn
    · simp [gasKernel_of_neg hn]
    · simp [hx, hn, Real.zero_rpow (neg_ne_zero.mpr hs)]
  · simp [gasKernel_of_ne_zero hs hx]

/-- A uniform power bound on the kernel outside the unit ball. -/
theorem gasKernel_toReal_tail {β : ℝ} (hβ : -s < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E, 1 ≤ ‖z‖ → ‖(gasKernel s z).toReal‖ ≤ C * ‖z‖ ^ β := by
  by_cases hs0 : s = 0
  · subst s
    simp only [neg_zero] at hβ
    refine ⟨β⁻¹, by positivity, fun z hz ↦ ?_⟩
    rw [gasKernel_zero_toReal, norm_neg, Real.norm_of_nonneg (Real.log_nonneg hz),
      inv_mul_eq_div]
    exact Real.log_le_rpow_div (norm_nonneg z) hβ
  · refine ⟨|s|⁻¹, by positivity, fun z hz ↦ ?_⟩
    rw [gasKernel_toReal_of_ne_zero hs0, norm_div, Real.norm_eq_abs s,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hz hβ.le) (abs_nonneg _)

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {f : E → ℝ}

/-- The real representative of the interaction kernel is locally integrable below
the hypersingular threshold, including the logarithmic exponent. -/
theorem locallyIntegrable_gasKernel_toReal (hs : s < (finrank ℝ E : ℝ)) :
    LocallyIntegrable (fun x : E ↦ (gasKernel s x).toReal) volume := by
  by_cases hs0 : s = 0
  · subst s
    simp_rw [gasKernel_zero_toReal]
    exact locallyIntegrable_log_norm.neg
  simp_rw [gasKernel_toReal_of_ne_zero hs0]
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine ((integrableOn_norm_rpow_ball (R := R + 1) (neg_lt_neg hs)).mono_set
    fun x hx ↦ ?_).div_const s
  rw [mem_ball, dist_zero_right]
  exact (hR x hx).trans_lt (lt_add_one R)

/-- The translated kernel is jointly integrable over any compact set of pairs. -/
theorem integrableOn_gasKernel_sub_toReal (hs : s < (finrank ℝ E : ℝ))
    {K : Set (E × E)} (hK : IsCompact K) :
    IntegrableOn (fun p ↦ (gasKernel s (p.1 - p.2)).toReal) K (volume.prod μ) := by
  have hΔ := hK.image (continuous_fst.sub continuous_snd)
  have h := ((locallyIntegrable_gasKernel_toReal hs).integrableOn_isCompact hΔ
    |>.integrable_indicator hΔ.measurableSet).comp_fst μ
  refine ((measurePreserving_sub_prod volume μ).integrable_comp_of_integrable h).integrableOn
    |>.congr_fun ?_ hK.measurableSet
  intro p hp
  exact indicator_of_mem (mem_image_of_mem (fun q : E × E ↦ q.1 - q.2) hp)
    (fun z : E ↦ (gasKernel s z).toReal)

private theorem integrable_gasKernel_sub_restrict (hs : s < (finrank ℝ E : ℝ))
    (hμ : IsCompact μ.support) {K : Set E} (hK : IsCompact K) :
    Integrable (fun p ↦ (gasKernel s (p.1 - p.2)).toReal) ((volume.restrict K).prod μ) := by
  have h := integrableOn_gasKernel_sub_toReal (μ := μ) hs (hK.prod hμ)
  rwa [IntegrableOn, ← Measure.prod_restrict,
    Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ a ∂μ, a ∈ μ.support from μ.support_mem_ae)] at h

/-- A compactly supported finite source defines a locally integrable base potential. -/
theorem locallyIntegrable_gasKernelPotential (hs : s < (finrank ℝ E : ℝ))
    (hμ : IsCompact μ.support) :
    LocallyIntegrable (gasKernelPotential s μ) volume :=
  locallyIntegrable_iff.mpr fun _ hK ↦
    (integrable_gasKernel_sub_restrict hs hμ hK).integral_prod_left

/-- Absolute convergence of the base potential for almost every observation point. -/
theorem ae_integrable_gasKernel_sub_toReal (hs : s < (finrank ℝ E : ℝ))
    (hμ : IsCompact μ.support) :
    ∀ᵐ x, Integrable (fun a ↦ (gasKernel s (x - a)).toReal) μ := by
  have h (n : ℕ) : ∀ᵐ x, x ∈ closedBall (0 : E) (n : ℝ) →
      Integrable (fun a ↦ (gasKernel s (x - a)).toReal) μ :=
    (ae_restrict_iff' measurableSet_closedBall).mp
      (integrable_gasKernel_sub_restrict hs hμ (isCompact_closedBall _ _)).prod_right_ae
  filter_upwards [ae_all_iff.mpr h] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact hx n (by simpa [mem_closedBall] using hn.le)

/-- For almost every observation point, taking the real representative of the kernel
does not change its values at almost every source point, even for atomic sources. -/
theorem ae_coe_toReal_gasKernel_sub [Nontrivial E] (s : ℝ) (μ : Measure E) [SFinite μ] :
    ∀ᵐ x, ∀ᵐ a ∂μ, ((gasKernel s (x - a)).toReal : EReal) = gasKernel s (x - a) := by
  have h : ∀ᵐ x, ∀ᵐ a ∂μ, x ≠ a := by
    rw [Measure.ae_ae_comm (p := fun x a : E ↦ x ≠ a)
      (isClosed_eq continuous_fst continuous_snd).measurableSet.compl]
    exact ae_of_all _ fun a ↦ volume.ae_ne a
  filter_upwards [h] with x hx
  filter_upwards [hx] with a ha
  rcases eq_or_ne s 0 with rfl | hs
  · rw [gasKernel_zero_apply_of_ne_zero (sub_ne_zero.mpr ha), EReal.toReal_coe]
  · rw [gasKernel_of_ne_zero hs (sub_ne_zero.mpr ha), EReal.toReal_coe]

/-- Joint integrability for all translates with source in a fixed compact set.
For positive exponents no extra moment is needed. -/
theorem integrable_gasKernel_sub_toReal_mul (hs : s < (finrank ℝ E : ℝ))
    (hμ : IsCompact μ.support) (hc : Continuous f) (hi : Integrable f)
    (hm : 0 < s ∨ ∃ β : ℝ, max 0 (-s) < β ∧ Integrable (fun x ↦ ‖x‖ ^ β * f x)) :
    Integrable (fun p ↦ (gasKernel s (p.1 - p.2)).toReal * f p.1) (volume.prod μ) := by
  obtain ⟨β, hβ0, hβs, hβ⟩ :
      ∃ β : ℝ, 0 ≤ β ∧ -s < β ∧ Integrable (fun x ↦ ‖x‖ ^ β * f x) := by
    rcases hm with hs0 | ⟨β, hβ, hm⟩
    · exact ⟨0, le_rfl, neg_neg_of_pos hs0, by simpa using hi⟩
    · exact ⟨β, (max_lt_iff.mp hβ).1.le, (max_lt_iff.mp hβ).2, hm⟩
  obtain ⟨C, hC, hbound⟩ := gasKernel_toReal_tail (E := E) hβs
  obtain ⟨R, hR⟩ := hμ.isBounded.exists_norm_le
  let K := closedBall (0 : E) (R + 1) ×ˢ μ.support
  have hK : IsCompact K := (isCompact_closedBall _ _).prod hμ
  rw [← integrableOn_univ, ← union_compl_self K, integrableOn_union]
  refine ⟨(integrableOn_gasKernel_sub_toReal hs hK).mul_continuousOn
    (hc.comp continuous_fst).continuousOn hK, ?_⟩
  have hg : Measurable (fun x : E ↦ (gasKernel s x).toReal) := by
    by_cases hs0 : s = 0
    · subst s
      simp_rw [gasKernel_zero_toReal]
      exact measurable_id.norm.log.neg
    · simp_rw [gasKernel_toReal_of_ne_zero hs0]
      fun_prop
  refine (((hβ.norm.const_mul (C * 2 ^ β)).comp_fst μ).restrict (s := Kᶜ)).mono'
    (((hg.comp (measurable_fst.sub measurable_snd)).mul
      (hc.measurable.comp measurable_fst)).aestronglyMeasurable) ?_
  have ha : ∀ᵐ p : E × E ∂(volume.prod μ), p.2 ∈ μ.support :=
    Measure.quasiMeasurePreserving_snd.ae μ.support_mem_ae
  filter_upwards [ae_restrict_mem hK.measurableSet.compl, ae_restrict_of_ae ha] with p hp hp₂
  have hx : R + 1 < ‖p.1‖ := by
    by_contra! hn
    exact hp ⟨by simpa [mem_closedBall] using hn, hp₂⟩
  have hlow : 1 ≤ ‖p.1 - p.2‖ := by
    linarith [hR p.2 hp₂, norm_sub_norm_le p.1 p.2]
  have hupp : ‖p.1 - p.2‖ ≤ 2 * ‖p.1‖ := by
    linarith [hR p.2 hp₂, norm_sub_le p.1 p.2]
  have hg' := (hbound _ hlow).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) hupp hβ0) hC)
  rw [Real.mul_rpow (by norm_num) (norm_nonneg _), ← mul_assoc] at hg'
  simp only [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg p.1) β),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hg' (norm_nonneg _)

/-- Absolute integrability of the point-source pairing, recovered with a Dirac source. -/
theorem integrable_gasKernel_toReal_mul (hs : s < (finrank ℝ E : ℝ))
    (hc : Continuous f) (hi : Integrable f)
    (hm : 0 < s ∨ ∃ β : ℝ, max 0 (-s) < β ∧ Integrable (fun x ↦ ‖x‖ ^ β * f x)) :
    Integrable (fun x ↦ (gasKernel s x).toReal * f x) := by
  have hμ : IsCompact (Measure.dirac (0 : E)).support := by
    rw [Measure.support_dirac]
    exact isCompact_singleton.closure
  simpa using (integrable_gasKernel_sub_toReal_mul hs hμ hc hi hm).integral_prod_left

end TauCeti
