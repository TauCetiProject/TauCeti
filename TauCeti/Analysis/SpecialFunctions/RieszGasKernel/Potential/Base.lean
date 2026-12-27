/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Integrability of the gas kernel against a decaying test

On compact sets, use translation invariance and local integrability at the pole.
For a source with compact support the tail estimate is uniform over translations by
points of that support. A moment of order `-s` suffices for negative exponents, any
positive moment suffices for the logarithm, and positive exponents need no extra moment.
-/

public section
noncomputable section

open MeasureTheory Module Set Metric
open scoped ENNReal

namespace TauCeti

section
variable {E : Type*} [SeminormedAddGroup E]

/-- Real representative of the base potential, defined by the Bochner integral. -/
def gasKernelPotential [MeasurableSpace E] (s : ℝ) (μ : Measure E) (x : E) : ℝ :=
  ∫ a, (gasKernel s (x - a)).toReal ∂μ

/-- Evaluate the potential by integrating the real representative. -/
theorem gasKernelPotential_apply [MeasurableSpace E] (s : ℝ) (μ : Measure E) (x : E) :
    gasKernelPotential s μ x = ∫ a, (gasKernel s (x - a)).toReal ∂μ := (rfl)

/-- The potential of a point source is the translated kernel. -/
@[simp] theorem gasKernelPotential_dirac [MeasurableSpace E] [MeasurableSingletonClass E]
    (s : ℝ) (a x : E) :
    gasKernelPotential s (Measure.dirac a) x = (gasKernel s (x - a)).toReal := by
  rw [gasKernelPotential_apply, integral_dirac]

/-- The zero measure has zero potential. -/
@[simp] theorem gasKernelPotential_zero_measure [MeasurableSpace E] (s : ℝ) (x : E) :
    gasKernelPotential s (0 : Measure E) x = 0 := by
  rw [gasKernelPotential_apply, integral_zero_measure]

/-- Scaling the measure scales its potential by the real value of the coefficient. -/
@[simp] theorem gasKernelPotential_smul_measure [MeasurableSpace E]
    (s : ℝ) (μ : Measure E) (c : ℝ≥0∞) (x : E) :
    gasKernelPotential s (c • μ) x = c.toReal * gasKernelPotential s μ x := by
  simp only [gasKernelPotential_apply, integral_smul_measure, smul_eq_mul]

/-- The potential of a sum is additive wherever both integrals converge absolutely. -/
theorem gasKernelPotential_add_measure [MeasurableSpace E] {s : ℝ} {μ ν : Measure E} {x : E}
    (hμ : Integrable (fun a ↦ (gasKernel s (x - a)).toReal) μ)
    (hν : Integrable (fun a ↦ (gasKernel s (x - a)).toReal) ν) :
    gasKernelPotential s (μ + ν) x = gasKernelPotential s μ x + gasKernelPotential s ν x := by
  simp only [gasKernelPotential_apply, integral_add_measure hμ hν]

end

variable {E : Type*} [NormedAddCommGroup E] {s : ℝ}
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {μ : Measure E} [IsFiniteMeasure μ] {f : E → ℝ}

/-- The real representative of the interaction kernel is locally integrable below
the hypersingular threshold, including the logarithmic exponent. -/
theorem locallyIntegrable_gasKernel_toReal (hs : s < (finrank ℝ E : ℝ)) :
    LocallyIntegrable (fun x : E ↦ (gasKernel s x).toReal) ρ := by
  by_cases hs0 : s = 0
  · subst s
    simp_rw [gasKernel_zero_toReal]
    exact locallyIntegrable_log_norm.neg
  simp_rw [gasKernel_toReal_of_ne_zero hs0]
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  simpa only [IntegrableOn, zero_sub, norm_neg] using
    (integrableOn_norm_sub_rpow_of_isBounded (mu := ρ) (neg_lt_neg hs)
      hK.isBounded (0 : E)).div_const s

/-- The translated kernel is jointly integrable over any compact set of pairs. -/
theorem integrableOn_gasKernel_sub_toReal (hs : s < (finrank ℝ E : ℝ))
    {K : Set (E × E)} (hK : IsCompact K) :
    IntegrableOn (fun p ↦ (gasKernel s (p.1 - p.2)).toReal) K (ρ.prod μ) := by
  have hΔ := hK.image (continuous_fst.sub continuous_snd)
  have h := ((locallyIntegrable_gasKernel_toReal (ρ := ρ) hs).integrableOn_isCompact hΔ
    |>.integrable_indicator hΔ.measurableSet).comp_fst μ
  refine ((measurePreserving_sub_prod ρ μ).integrable_comp_of_integrable h).integrableOn
    |>.congr_fun ?_ hK.measurableSet
  intro p hp
  exact indicator_of_mem (mem_image_of_mem (fun q : E × E ↦ q.1 - q.2) hp)
    (fun z : E ↦ (gasKernel s z).toReal)

private theorem integrable_gasKernel_sub_restrict (hs : s < (finrank ℝ E : ℝ))
    (hμ : IsCompact μ.support) {K : Set E} (hK : IsCompact K) :
    Integrable (fun p ↦ (gasKernel s (p.1 - p.2)).toReal) ((ρ.restrict K).prod μ) := by
  have h := integrableOn_gasKernel_sub_toReal (ρ := ρ) (μ := μ) hs (hK.prod hμ)
  rwa [IntegrableOn, ← Measure.prod_restrict,
    Measure.restrict_eq_self_of_ae_mem (Filter.eventually_mem_set.mpr μ.support_mem_ae)] at h

/-- A compactly supported finite source defines a locally integrable base potential. -/
theorem locallyIntegrable_gasKernelPotential (hs : s < (finrank ℝ E : ℝ))
    (hμ : IsCompact μ.support) :
    LocallyIntegrable (gasKernelPotential s μ) ρ :=
  locallyIntegrable_iff.mpr fun _ hK ↦
    (integrable_gasKernel_sub_restrict hs hμ hK).integral_prod_left

/-- Absolute convergence of the base potential for almost every observation point. -/
theorem ae_integrable_gasKernel_sub_toReal (hs : s < (finrank ℝ E : ℝ))
    (hμ : IsCompact μ.support) :
    ∀ᵐ x ∂ρ, Integrable (fun a ↦ (gasKernel s (x - a)).toReal) μ := by
  rw [← Measure.restrict_univ (μ := ρ), ← iUnion_compactCovering, ae_restrict_iUnion_iff]
  exact fun n ↦
    (integrable_gasKernel_sub_restrict hs hμ (isCompact_compactCovering E n)).prod_right_ae

/-- For almost every observation point, taking the real representative of the kernel
does not change its values at almost every source point, even for atomic sources. -/
theorem ae_coe_toReal_gasKernel_sub [Nontrivial E] (s : ℝ) (μ : Measure E) [SFinite μ] :
    ∀ᵐ x ∂ρ, ∀ᵐ a ∂μ, ((gasKernel s (x - a)).toReal : EReal) = gasKernel s (x - a) := by
  have h : ∀ᵐ x ∂ρ, ∀ᵐ a ∂μ, x ≠ a := by
    rw [Measure.ae_ae_comm (p := fun x a : E ↦ x ≠ a)
      (isClosed_eq continuous_fst continuous_snd).measurableSet.compl]
    exact ae_of_all _ fun a ↦ ρ.ae_ne a
  filter_upwards [h] with x hx
  filter_upwards [hx] with a ha
  rcases eq_or_ne s 0 with rfl | hs
  · rw [gasKernel_zero_apply_of_ne_zero (sub_ne_zero.mpr ha), EReal.toReal_coe]
  · rw [gasKernel_of_ne_zero hs (sub_ne_zero.mpr ha), EReal.toReal_coe]

/-- Joint integrability for all translates with source in a fixed compact set.
For positive exponents no extra moment is needed. -/
theorem integrable_gasKernel_sub_toReal_mul (hs : s < (finrank ℝ E : ℝ))
    (hμ : IsCompact μ.support) (hc : Continuous f) (hi : Integrable f ρ)
    (hm : 0 < s ∨ ∃ β : ℝ, 0 < β ∧ -s ≤ β ∧ Integrable (fun x ↦ ‖x‖ ^ β * f x) ρ) :
    Integrable (fun p ↦ (gasKernel s (p.1 - p.2)).toReal * f p.1) (ρ.prod μ) := by
  obtain ⟨β, hβ0, hβs, hlog, hβ⟩ :
      ∃ β : ℝ, 0 ≤ β ∧ -s ≤ β ∧ (s = 0 → 0 < β) ∧ Integrable (fun x ↦ ‖x‖ ^ β * f x) ρ := by
    rcases hm with hs0 | ⟨β, hβ, hβs, hm⟩
    · exact ⟨0, le_rfl, (neg_neg_of_pos hs0).le, fun h ↦ (hs0.ne h.symm).elim, by simpa using hi⟩
    · exact ⟨β, hβ.le, hβs, fun _ ↦ hβ, hm⟩
  obtain ⟨C, hC, hbound⟩ := gasKernel_toReal_tail (E := E) hβs hlog
  obtain ⟨R, hR⟩ := hμ.isBounded.exists_norm_le
  let K := closedBall (0 : E) (R + 1) ×ˢ μ.support
  have hK : IsCompact K := (isCompact_closedBall _ _).prod hμ
  rw [← integrableOn_univ, ← union_compl_self K, integrableOn_union]
  refine ⟨(integrableOn_gasKernel_sub_toReal hs hK).mul_continuousOn
    (hc.comp continuous_fst).continuousOn hK, ?_⟩
  have hg := (locallyIntegrable_gasKernel_toReal (ρ := ρ) hs).aestronglyMeasurable
    |>.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub ρ μ)
  refine (((hβ.norm.const_mul (C * 2 ^ β)).comp_fst μ).restrict (s := Kᶜ)).mono'
    ((hg.mul hi.aestronglyMeasurable.comp_fst).restrict) ?_
  have ha : ∀ᵐ p : E × E ∂(ρ.prod μ), p.2 ∈ μ.support :=
    Measure.quasiMeasurePreserving_snd.ae (Filter.eventually_mem_set.mpr μ.support_mem_ae)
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
    (hc : Continuous f) (hi : Integrable f ρ)
    (hm : 0 < s ∨ ∃ β : ℝ, 0 < β ∧ -s ≤ β ∧ Integrable (fun x ↦ ‖x‖ ^ β * f x) ρ) :
    Integrable (fun x ↦ (gasKernel s x).toReal * f x) ρ := by
  have hμ := Measure.isCompact_support_dirac (0 : E)
  simpa using (integrable_gasKernel_sub_toReal_mul hs hμ hc hi hm).integral_prod_left

end TauCeti
