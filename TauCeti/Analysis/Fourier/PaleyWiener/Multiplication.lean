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
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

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
    (hF : Continuous F) (h : (fun z ↦ z * F z) ∈ paleyWienerSpace t ht) :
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
  apply (differentiable_paleyWienerFunction t φ).continuous.ext_on
    (dense_compl_singleton (0 : ℂ)) hF
  intro z hz
  exact mul_left_cancel₀ (fun hzero ↦ hz hzero) (hP z)

/-- For a continuous function, multiplication by the argument belongs to the Paley–Wiener
space exactly when there is an absolutely continuous density with square-integrable derivative
and zero endpoint values. -/
theorem mul_mem_paleyWienerSpace_iff (ht : 0 ≤ t) {F : ℂ → ℂ}
    (hF : Continuous F) :
    (fun z ↦ z * F z) ∈ paleyWienerSpace t ht ↔
      ∃ φ : ℝ → ℂ, AbsolutelyContinuousOnInterval φ (-t) t ∧
        MemLp (deriv φ) 2 (volume.restrict (Ioc (-t) t)) ∧
        φ (-t) = 0 ∧ φ t = 0 ∧ paleyWienerFunction t φ = F := by
  refine ⟨exists_primitive_of_mul_mem ht hF, ?_⟩
  rintro ⟨φ, hac, hφ', ha, hb, rfl⟩
  exact (mem_paleyWienerSpace_iff ht).mpr
    ⟨fun s ↦ I * deriv φ s, hφ'.const_mul I,
      funext fun z ↦ (mul_paleyWienerFunction_of_absolutelyContinuousOnInterval hac ha hb z).symm⟩

private def endpointCutoff (t : ℝ) (n : ℕ) (s : ℝ) : ℂ :=
  (1 - Real.exp (-(n * (t ^ 2 - s ^ 2))) : ℝ)

private theorem contDiff_endpointCutoff (t : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (endpointCutoff t n) := by
  have hof : ContDiff ℝ ∞ (fun x : ℝ ↦ (x : ℂ)) := ofRealCLM.contDiff
  unfold endpointCutoff
  fun_prop

private theorem dense_endpoint_zero_densities (t : ℝ) :
    Dense {f : Lp ℂ 2 (volume.restrict (Ioc (-t) t)) |
      ∃ φ : ℝ → ℂ, f =ᵐ[volume.restrict (Ioc (-t) t)] φ ∧ ContDiff ℝ ∞ φ ∧
        φ (-t) = 0 ∧ φ t = 0} := by
  refine dense_closure.1 ((Lp.dense_hasCompactSupport_contDiff (F := ℂ)
    (μ := volume.restrict (Ioc (-t) t)) (p := 2) (by simp)).mono ?_)
  rintro f ⟨φ, hφ, _, hφc⟩
  let ψ : ℕ → ℝ → ℂ := fun n s ↦ endpointCutoff t n s * φ s
  have hc (n : ℕ) : ContDiff ℝ ∞ (ψ n) := (contDiff_endpointCutoff t n).mul hφc
  have hp (n : ℕ) : MemLp (ψ n) 2 (volume.restrict (Ioc (-t) t)) :=
    (hc n).continuous.memLp_restrict_Ioc 2
  have hnorm (n : ℕ) : ∀ᵐ s ∂volume.restrict (Ioc (-t) t), ‖ψ n s‖ ≤ ‖φ s‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsq : 0 ≤ t ^ 2 - s ^ 2 := by
      have hst := hs.1.le
      have hts := hs.2
      nlinarith [mul_nonneg (show 0 ≤ t + s by linarith) (show 0 ≤ t - s by linarith)]
    have he : Real.exp (-(n * (t ^ 2 - s ^ 2))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) hsq))
    simp only [ψ, norm_mul, endpointCutoff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr he)]
    exact mul_le_of_le_one_left (norm_nonneg (φ s)) (sub_le_self _ (Real.exp_pos _).le)
  have hlim : ∀ᵐ s ∂volume.restrict (Ioc (-t) t),
      Tendsto (fun n ↦ ψ n s) atTop (𝓝 (φ s)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsq : 0 < t ^ 2 - s ^ 2 := by
      nlinarith [mul_pos (show 0 < t + s by linarith [hs.1])
        (show 0 < t - s by linarith [hs.2])]
    have hl := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hsq)
    have hh := (continuous_ofReal.tendsto (1 - 0)).comp (tendsto_const_nhds.sub hl)
    simpa [ψ, endpointCutoff, Function.comp_apply] using hh.mul_const (φ s)
  refine mem_closure_of_tendsto
    (tendsto_toLp_of_ae_tendsto_of_norm_le (by simp) hp hφ hnorm hlim) ?_
  exact .of_forall fun n ↦ ⟨ψ n, (hp n).coeFn_toLp, hc n,
    by simp [ψ, endpointCutoff], by simp [ψ, endpointCutoff]⟩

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
      (continuous_paleyWienerBoundary ht) ⟨f, dense_endpoint_zero_densities t f, rfl⟩)
    rintro _ ⟨g, ⟨φ, hφ, hc, ha, hb⟩, rfl⟩
    have he := paleyWienerFunction_congr_ae_restrict ht hφ
    have hF : paleyWienerFunction t φ ∈ paleyWienerSpace t ht := by
      rw [← he]
      exact (mem_paleyWienerSpace_iff ht).mpr ⟨g, Lp.memLp g, rfl⟩
    have hFc := (differentiable_paleyWienerFunction t φ).continuous
    refine ⟨_, hF, (mul_mem_paleyWienerSpace_iff ht hFc).mpr ⟨φ, ?_, ?_, ha, hb, rfl⟩, ?_⟩
    · exact (hc.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
    · exact (hc.continuous_deriv (by simp)).memLp_restrict_Ioc 2
    · simpa only [he] using paleyWienerBoundary_ae_eq ht g

end TauCeti
