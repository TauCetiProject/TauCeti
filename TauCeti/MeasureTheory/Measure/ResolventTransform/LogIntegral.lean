/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.MeasureTheory.Measure.ResolventTransform.Atoms
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Kernel
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Logarithmic integrals on the imaginary axis

For a finite real measure with integrable `log (x² + 1)`, the derivative of the regularized
logarithmic integral at a nonzero height is the imaginary part of the resolvent transform.
The regularized integral converges to the logarithmic integral as the height decreases to zero
when the imaginary part of the transform is bounded above near zero.
-/

public section

open Filter Set
open Real (hasDerivAt_half_log_add_sq)
open scoped Topology

namespace MeasureTheory

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- The vertical derivative of the regularized logarithmic integral at a nonzero height is
the imaginary part of the resolvent transform. -/
theorem hasDerivAt_integral_half_log_add_sq
    (hlog : Integrable (fun x ↦ Real.log (x ^ 2 + 1)) μ) {η : ℝ} (hη : η ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, Real.log (x ^ 2 + t ^ 2) / 2 ∂μ)
      (resolventTransform μ (η * Complex.I)).im η := by
  rw [im_resolventTransform]
  simp only [Complex.mul_I_im, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, sub_zero]
  have hη₀ := abs_pos.mpr hη
  have hlocal : {t : ℝ | |η| / 2 < |t|} ∈ 𝓝 η :=
    continuous_abs.continuousAt (Ioi_mem_nhds (half_lt_self hη₀))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x : ℝ ↦ Real.log (x ^ 2 + t ^ 2) / 2)
    (F' := fun t x : ℝ ↦ t / (x ^ 2 + t ^ 2)) (bound := fun _ ↦ (|η| / 2)⁻¹)
    hlocal (Eventually.of_forall fun t ↦
      (by fun_prop : Measurable (fun x : ℝ ↦ Real.log (x ^ 2 + t ^ 2) / 2)).aestronglyMeasurable)
    (integrable_half_log_add_sq hlog hη)
    ((by fun_prop : Measurable (fun x : ℝ ↦ η / (x ^ 2 + η ^ 2))).aestronglyMeasurable)
    ?_ (integrable_const _) ?_).2
  · refine ae_of_all _ fun x t (ht : |η| / 2 < |t|) ↦ ?_
    have ht₀ : 0 < |t| := (half_pos hη₀).trans ht
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 + t ^ 2)]
    calc
      |t| / (x ^ 2 + t ^ 2) ≤ |t| / t ^ 2 :=
        by
          rw [← sq_abs t]
          exact div_le_div_of_nonneg_left ht₀.le (sq_pos_of_pos ht₀)
            (le_add_of_nonneg_left (sq_nonneg x))
      _ = |t|⁻¹ := by rw [← sq_abs]; field_simp
      _ ≤ (|η| / 2)⁻¹ := inv_anti₀ (half_pos hη₀) ht.le
  · refine ae_of_all _ fun x t ht ↦ hasDerivAt_half_log_add_sq x ?_
    have ht₀ : t ≠ 0 := abs_pos.mp ((half_pos hη₀).trans ht)
    positivity

private theorem exists_eventually_integrable_and_integral_norm_half_log_add_sq_le
    (hlog : Integrable (fun x ↦ Real.log (x ^ 2 + 1)) μ) {C : ℝ}
    (h : ∀ᶠ η : ℝ in 𝓝[>] 0, (resolventTransform μ (η * Complex.I)).im ≤ C) :
    ∃ M : ℝ, ∀ᶠ η : ℝ in 𝓝[>] 0, Integrable (fun x ↦ Real.log (x ^ 2 + η ^ 2) / 2) μ ∧
      (∫ x, ‖Real.log (x ^ 2 + η ^ 2) / 2‖ ∂μ) ≤ M := by
  have hnear : ∀ᶠ η : ℝ in 𝓝[>] 0,
      η ∈ Ioo 0 1 ∧ (resolventTransform μ (η * Complex.I)).im ≤ C := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, h] with η hη hηC using ⟨hη, hηC⟩
  obtain ⟨b, hb, hinside⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  have hb₀ : 0 < b := hb
  have hhalf : b / 2 ∈ Ioo 0 b := ⟨half_pos hb₀, half_lt_self hb₀⟩
  have hhalf₁ : b / 2 < 1 := (hinside hhalf).1.2
  refine ⟨(∫ x, Real.log (x ^ 2 + 1) ∂μ) -
      (∫ x, Real.log (x ^ 2 + (b / 2) ^ 2) / 2 ∂μ) + C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hhalf.1] with η hη
  have hint := integrable_half_log_add_sq hlog hη.1.ne'
  refine ⟨hint, ?_⟩
  have him_nonneg (t : ℝ) (ht : 0 < t) : 0 ≤ (resolventTransform μ (t * Complex.I)).im := by
    by_cases hμ : μ = 0
    · simp [hμ, resolventTransform_zero_measure]
    · exact (im_resolventTransform_pos hμ (by simpa using ht)).le
  have hbound := (convex_Ioo (0 : ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (ht : t ∈ Ioo (0 : ℝ) b) ↦
      (hasDerivAt_integral_half_log_add_sq hlog ht.1.ne').hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_of_nonneg (him_nonneg t ht.1)]
      exact (hinside ht).2)
    hhalf ⟨hη.1, hη.2.trans hhalf.2⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hη.2), neg_sub] at hbound
  have hC : 0 ≤ C :=
    (him_nonneg (b / 2) hhalf.1).trans (hinside hhalf).2
  have habs (x : ℝ) : ‖Real.log (x ^ 2 + η ^ 2) / 2‖ ≤
      Real.log (x ^ 2 + 1) - Real.log (x ^ 2 + η ^ 2) / 2 := by
    rw [Real.norm_eq_abs, abs_le]
    have h₁ := Real.log_nonneg (le_add_of_nonneg_left (sq_nonneg x))
    have hs : x ^ 2 + η ^ 2 ≤ x ^ 2 + 1 := by nlinarith [hη.1, hη.2.trans hhalf₁]
    have h₂ := Real.log_le_log (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hη.1)) hs
    constructor <;> linarith
  calc
    ∫ x, ‖Real.log (x ^ 2 + η ^ 2) / 2‖ ∂μ ≤
        ∫ x, Real.log (x ^ 2 + 1) - Real.log (x ^ 2 + η ^ 2) / 2 ∂μ :=
      integral_mono hint.norm (hlog.sub hint) habs
    _ ≤ _ := by
      rw [integral_sub hlog hint]
      have hmul : C * (b / 2 - η) ≤ C :=
        mul_le_of_le_one_right hC (by linarith [hη.1])
      have hb := hbound.trans hmul
      linarith [neg_le_of_abs_le hb]

/-- A finite measure with a logarithmic moment at infinity and a bounded imaginary resolvent
near zero has an integrable logarithm. Its regularized logarithmic integrals converge to the
logarithmic integral as the height decreases to zero. -/
theorem integrable_log_and_tendsto_integral_half_log_add_sq
    (hlog : Integrable (fun x ↦ Real.log (x ^ 2 + 1)) μ) {C : ℝ}
    (h : ∀ᶠ η : ℝ in 𝓝[>] 0, (resolventTransform μ (η * Complex.I)).im ≤ C) :
    Integrable Real.log μ ∧
      Tendsto (fun η : ℝ ↦ ∫ x, Real.log (x ^ 2 + η ^ 2) / 2 ∂μ) (𝓝[>] 0)
        (𝓝 (∫ x, Real.log x ∂μ)) := by
  let F (η x : ℝ) := Real.log (x ^ 2 + η ^ 2) / 2
  have hnonzero : ∀ᵐ x ∂μ, x ≠ 0 := by
    refine ae_ne_of_im_resolventTransform_le (C := C) ?_
    simpa using h
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun η ↦ F η x) (𝓝[>] 0) (𝓝 (Real.log x)) :=
    hnonzero.mono fun x hx ↦ by
      simpa [F, Real.log_norm_mul_I_sub, Real.log_abs] using
        Real.tendsto_log_norm_add_mul_I_sub 0 x hx
  have hmeas (t : ℝ) : AEStronglyMeasurable (F t) μ :=
    (by fun_prop : Measurable (fun x : ℝ ↦ Real.log (x ^ 2 + t ^ 2) / 2)).aestronglyMeasurable
  have hlog' : Integrable Real.log μ := by
    obtain ⟨M, hM⟩ := exists_eventually_integrable_and_integral_norm_half_log_add_sq_le hlog h
    refine (integrable_norm_iff Real.measurable_log.aestronglyMeasurable).mp
      (TauCeti.integrable_of_tendsto_of_integral_le (F := fun t x ↦ ‖F t x‖)
        (hM.mono fun _ ht ↦ ht.1.norm)
        (.of_forall fun _ ↦ ae_of_all _ fun _ ↦ norm_nonneg _)
        (hpoint.mono fun _ hx ↦ hx.norm) (hM.mono fun _ ht ↦ ht.2).frequently)
  refine ⟨hlog', tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ |Real.log x| + Real.log (x ^ 2 + 1)) (.of_forall hmeas) ?_
    (hlog'.abs.add hlog) hpoint⟩
  have h₀₁ : (0 : ℝ) < 1 := zero_lt_one
  filter_upwards [Ioo_mem_nhdsGT h₀₁] with t ht
  exact hnonzero.mono fun x hx ↦ by
    have hlo := Real.log_le_log (sq_pos_of_ne_zero hx)
      (le_add_of_nonneg_right (sq_nonneg t) : x ^ 2 ≤ x ^ 2 + t ^ 2)
    have hs : x ^ 2 + t ^ 2 ≤ x ^ 2 + 1 := by nlinarith [ht.1, ht.2]
    have hhi := Real.log_le_log (by positivity) hs
    norm_num [Real.log_pow] at hlo
    rw [Real.norm_eq_abs]
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [neg_abs_le (Real.log x), Real.log_nonneg (le_add_of_nonneg_left (sq_nonneg x))]
    · linarith [abs_nonneg (Real.log x), Real.log_nonneg (le_add_of_nonneg_left (sq_nonneg x))]

end MeasureTheory
