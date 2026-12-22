/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.PaleyWiener.Space
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Normed.Lp.SmoothApprox
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Multiplication by the argument in Paley–Wiener spaces

Multiplication of a Paley–Wiener function by the complex argument corresponds to multiplication
of the density derivative by `i`, provided the absolutely continuous density vanishes at both
endpoints. Conversely, one recovers such a density by integrating the transformed density.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace TauCeti

variable {t : ℝ} {φ ψ : ℝ → ℂ}

private theorem mul_transform_of_ae_hasDerivAt (hφ : AbsolutelyContinuousOnInterval φ (-t) t)
    (hφ' : ∀ᵐ s, s ∈ uIoc (-t) t → HasDerivAt φ (ψ s) s)
    (ha : φ (-t) = 0) (hb : φ t = 0) (z : ℂ) :
    z * paleyWienerFunction t φ z = paleyWienerFunction t (fun s ↦ I * ψ s) z := by
  let E : ℝ → ℂ := fun s ↦ cexp (I * s * z)
  have he : ContDiff ℝ 1 E := by
    have hr : ContDiff ℝ 1 (fun s : ℝ ↦ (s : ℂ)) := ofRealCLM.contDiff
    dsimp only [E]
    fun_prop
  have he' (s : ℝ) : HasDerivAt E (I * z * E s) s := by
    have h := (((hasDerivAt_id (s : ℂ)).const_mul I).mul_const z).cexp.comp_ofReal
    simpa [E, mul_comm, mul_left_comm, mul_assoc] using h
  have hp := hφ.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    he.contDiffOn.absolutelyContinuousOnInterval hφ' (Filter.Eventually.of_forall fun s _ ↦ he' s)
  simp only [ha, hb, zero_mul, sub_self, zero_sub] at hp
  have h1 : (∫ s in -t..t, φ s * (I * z * E s)) =
        (I * z) * (∫ s in -t..t, φ s * E s) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have h2 : (∫ s in -t..t, (I * ψ s) * E s) = I * (∫ s in -t..t, ψ s * E s) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [h1] at hp
  simp only [paleyWienerFunction_def]
  rw [h2]
  linear_combination -I * hp + z * (∫ s in -t..t, φ s * E s) * I_sq

/-- Multiplication by the argument differentiates an endpoint-zero absolutely continuous
density. -/
theorem mul_paleyWienerFunction_of_absolutelyContinuousOnInterval
    (hφ : AbsolutelyContinuousOnInterval φ (-t) t)
    (ha : φ (-t) = 0) (hb : φ t = 0) (z : ℂ) :
    z * paleyWienerFunction t φ z = paleyWienerFunction t (fun s ↦ I * deriv φ s) z := by
  apply mul_transform_of_ae_hasDerivAt hφ _ ha hb
  filter_upwards [hφ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with s hs hmem
  exact (hs (uIoc_subset_uIcc hmem)).hasDerivAt

private theorem exists_primitive_of_mul_mem (ht : 0 ≤ t) {F : ℂ → ℂ}
    (hF : ContinuousAt F 0) (h : (fun z ↦ z * F z) ∈ paleyWienerSpace t ht) :
    ∃ φ : ℝ → ℂ, AbsolutelyContinuousOnInterval φ (-t) t ∧
      MemLp (deriv φ) 2 (volume.restrict (Ioc (-t) t)) ∧
      φ (-t) = 0 ∧ φ t = 0 ∧ paleyWienerFunction t φ = F := by
  obtain ⟨ψ, hψ, hψF⟩ := (mem_paleyWienerSpace_iff ht).mp h
  have hψ₀ : ∫ s in -t..t, ψ s = 0 := by
    simpa [paleyWienerFunction_def] using congrFun hψF 0
  let φ := fun r ↦ ∫ s in -t..r, -I * ψ s
  have hψi := hψ.const_mul (-I)
  have hi : IntervalIntegrable (fun s ↦ -I * ψ s) volume (-t) t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_le_self ht)).mpr
      (hψi.integrable one_le_two)
  have hac : AbsolutelyContinuousOnInterval φ (-t) t :=
    hi.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have ha : φ (-t) = 0 := intervalIntegral.integral_same
  have hb : φ t = 0 := by
    simp only [φ, intervalIntegral.integral_const_mul, hψ₀, mul_zero]
  have hd : ∀ᵐ s ∂volume, s ∈ uIoc (-t) t → HasDerivAt φ (-I * ψ s) s := by
    filter_upwards [hi.ae_hasDerivAt_integral] with s hs hmem
    exact hs (uIoc_subset_uIcc hmem) (-t) left_mem_uIcc
  have hmem : MemLp (deriv φ) 2 (volume.restrict (Ioc (-t) t)) := by
    apply MemLp.ae_eq _ hψi
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [hd] with s hs hst
    exact (hs (uIoc_of_le (neg_le_self ht) ▸ hst)).deriv.symm
  refine ⟨φ, hac, hmem, ha, hb, ?_⟩
  have hP (z : ℂ) : z * paleyWienerFunction t φ z = z * F z := by
    rw [mul_transform_of_ae_hasDerivAt hac hd ha hb]
    have he : (fun s ↦ I * (-I * ψ s)) = ψ := by
      funext s
      rw [← mul_assoc, mul_neg, ← sq, I_sq, neg_neg, one_mul]
    rw [he, hψF]
  have heq (z : ℂ) (hz : z ≠ 0) : paleyWienerFunction t φ z = F z :=
    mul_left_cancel₀ hz (hP z)
  funext z
  by_cases hz : z = 0
  · subst z
    refine tendsto_nhds_unique_of_eventuallyEq
      (l := 𝓝[({0} : Set ℂ)ᶜ] 0)
      (differentiable_paleyWienerFunction t φ).continuous.continuousAt.continuousWithinAt
      hF.continuousWithinAt ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact heq z (fun hzero ↦ hz hzero)
  · exact heq z hz

/-- For a function continuous at zero, multiplication by the argument belongs to the Paley–Wiener
space exactly when there is an absolutely continuous density with square-integrable derivative
and zero endpoint values. -/
theorem mul_mem_paleyWienerSpace_iff (ht : 0 ≤ t) {F : ℂ → ℂ}
    (hF : ContinuousAt F 0) :
    (fun z ↦ z * F z) ∈ paleyWienerSpace t ht ↔
      ∃ φ : ℝ → ℂ, AbsolutelyContinuousOnInterval φ (-t) t ∧
        MemLp (deriv φ) 2 (volume.restrict (Ioc (-t) t)) ∧
        φ (-t) = 0 ∧ φ t = 0 ∧ paleyWienerFunction t φ = F := by
  refine ⟨exists_primitive_of_mul_mem ht hF, ?_⟩
  rintro ⟨φ, hac, hφ', ha, hb, rfl⟩
  exact (mem_paleyWienerSpace_iff ht).mpr
    ⟨fun s ↦ I * deriv φ s, hφ'.const_mul I,
      funext fun z ↦ (mul_paleyWienerFunction_of_absolutelyContinuousOnInterval hac ha hb z).symm⟩

/-- The real restrictions of (F\) with both `F` and `z ↦ z * F z` in the Paley–Wiener
space are dense in its real `L²` realization. -/
theorem closure_paleyWienerBoundarySpace_mul_mem (ht : 0 ≤ t) :
    closure {G : Lp ℂ 2 (volume : Measure ℝ) |
      ∃ F ∈ paleyWienerSpace t ht, (fun z ↦ z * F z) ∈ paleyWienerSpace t ht ∧
        G =ᵐ[(volume : Measure ℝ)] fun x : ℝ ↦ F x} =
    (paleyWienerBoundarySpace t ht : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  apply Subset.antisymm
  · apply closure_minimal _ (isClosed_paleyWienerBoundarySpace ht)
    rintro G ⟨F, hF, _, hG⟩
    exact (mem_paleyWienerBoundarySpace_iff ht).mpr ⟨F, hF, hG⟩
  · rw [paleyWienerBoundarySpace_eq_range]
    rintro G ⟨f, rfl⟩
    refine closure_mono ?_ (image_closure_subset_closure_image
      (continuous_paleyWienerBoundary ht)
      ⟨f, Lp.dense_contDiff_eq_zero_endpoints_Ioc (by simp : (2 : ENNReal) ≠ ⊤) (-t) t f, rfl⟩)
    rintro _ ⟨g, ⟨φ, hφ, hc, ha, hb⟩, rfl⟩
    have he := paleyWienerFunction_congr_ae_restrict ht hφ
    have hF : paleyWienerFunction t φ ∈ paleyWienerSpace t ht := by
      rw [← he]
      exact (mem_paleyWienerSpace_iff ht).mpr ⟨g, Lp.memLp g, rfl⟩
    have hFc := (differentiable_paleyWienerFunction t φ).continuous
    refine ⟨_, hF, (mul_mem_paleyWienerSpace_iff ht hFc.continuousAt).mpr
      ⟨φ, ?_, ?_, ha, hb, rfl⟩, ?_⟩
    · exact (hc.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
    · exact (hc.continuous_deriv (by simp)).memLp_restrict_Ioc 2
    · simpa only [he] using paleyWienerBoundary_ae_eq ht g

end TauCeti
