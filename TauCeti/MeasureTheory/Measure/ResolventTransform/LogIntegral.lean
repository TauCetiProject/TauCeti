/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.MeasureTheory.Measure.ResolventTransform.Atoms
import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Kernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic integrals on the imaginary axis

For a finite real measure, differentiating the regularized logarithmic integral in the
height gives the imaginary part of the resolvent transform. For a probability measure,
subtracting the logarithm of the height gives a function tending to zero at infinity.
At height zero, the logarithmic integral is recovered when the transform is bounded
near zero and the measure has an integrable logarithmic moment at infinity.
-/

public section

open Filter Set
open Real (hasDerivAt_half_log_add_sq measurable_half_log_add_sq)
open scoped Topology

namespace MeasureTheory

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
/-- A finite second moment implies integrability of the nonnegative logarithm of one plus
the square. -/
theorem integrable_log_sq_add_one (h : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    Integrable (fun x ↦ Real.log (x ^ 2 + 1)) μ := by
  refine h.mono ((Real.measurable_log.comp (by fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  have hpos : 0 < x ^ 2 + 1 := by positivity
  have hle := Real.log_le_sub_one_of_pos hpos
  have hnonneg := Real.log_nonneg (le_add_of_nonneg_left (sq_nonneg x))
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (sq_nonneg x)]
  linarith

/-- The assumption of a logarithmic moment at infinity suffices for integrability at every
nonzero height. -/
theorem integrable_half_log_add_sq (hlog : Integrable (fun x ↦ Real.log (x ^ 2 + 1)) μ)
    {η : ℝ} (hη : η ≠ 0) :
    Integrable (fun x ↦ Real.log (x ^ 2 + η ^ 2) / 2) μ := by
  refine (hlog.add (integrable_const |Real.log (η ^ 2)|)).mono
    (measurable_half_log_add_sq η).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hpos : 0 < x ^ 2 + η ^ 2 := by positivity
  have hlo := Real.log_le_log (by positivity : 0 < η ^ 2)
    (le_add_of_nonneg_left (sq_nonneg x) : η ^ 2 ≤ x ^ 2 + η ^ 2)
  have hhi := Real.log_le_log hpos (y := (x ^ 2 + 1) * max 1 (η ^ 2)) (by
    calc
      x ^ 2 + η ^ 2 ≤ x ^ 2 * max 1 (η ^ 2) + max 1 (η ^ 2) :=
        add_le_add (le_mul_of_one_le_right (sq_nonneg _) (le_max_left _ _)) (le_max_right _ _)
      _ = _ := by ring)
  rw [Real.log_mul (by positivity) (by positivity)] at hhi
  have hmax : Real.log (max 1 (η ^ 2)) ≤ |Real.log (η ^ 2)| := by
    rcases le_total 1 (η ^ 2) with h | h
    · rw [max_eq_right h]
      exact le_abs_self _
    · simp [max_eq_left h]
  have hx : 0 ≤ Real.log (x ^ 2 + 1) := Real.log_nonneg (by nlinarith [sq_nonneg x])
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (add_nonneg hx (abs_nonneg _))]
  exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (η ^ 2)), abs_nonneg (Real.log (η ^ 2))],
    by linarith [abs_nonneg (Real.log (η ^ 2))]⟩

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
    hlocal (Eventually.of_forall (fun t ↦ (measurable_half_log_add_sq t).aestronglyMeasurable))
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

omit [IsFiniteMeasure μ] in
/-- At large heights, the regularized logarithmic integral of a probability measure is
asymptotic to the logarithm of the height with a difference tending to zero. -/
theorem tendsto_integral_half_log_add_sq_sub_log [IsProbabilityMeasure μ]
    (hlog : Integrable (fun x ↦ Real.log (x ^ 2 + 1)) μ) :
    Tendsto (fun η : ℝ ↦ (∫ x, Real.log (x ^ 2 + η ^ 2) / 2 ∂μ) - Real.log η)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun η : ℝ ↦ ∫ x, Real.log (x ^ 2 / η ^ 2 + 1) / 2 ∂μ)
      atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ Real.log (x ^ 2 + 1))
      (Eventually.of_forall fun t ↦ (Measurable.div_const (Real.measurable_log.comp
        (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2 / t ^ 2 + 1))) 2).aestronglyMeasurable)
      ?_ hlog ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with η hη
      refine ae_of_all _ fun x ↦ ?_
      have hlo : 0 ≤ Real.log (x ^ 2 / η ^ 2 + 1) :=
        Real.log_nonneg (le_add_of_nonneg_left (by positivity))
      rw [Real.norm_of_nonneg (div_nonneg hlo (by norm_num))]
      have hsq : 1 ≤ η ^ 2 := by nlinarith
      have hx := Real.log_le_log (by positivity : 0 < x ^ 2 / η ^ 2 + 1)
        (add_le_add_left (div_le_self (sq_nonneg x) hsq) 1)
      have hbase : 1 ≤ x ^ 2 + 1 := le_add_of_nonneg_left (sq_nonneg x)
      linarith [Real.log_nonneg hbase]
    · refine ae_of_all _ fun x ↦ ?_
      have hinv := tendsto_inv_atTop_zero (𝕜 := ℝ)
      have hh := ((hinv.pow 2).const_mul (x ^ 2)).add_const 1
      have hq : Tendsto (fun η : ℝ ↦ x ^ 2 / η ^ 2 + 1) atTop (𝓝 1) := by
        simpa [div_eq_mul_inv] using hh
      have hh' := ((Real.continuousAt_log one_ne_zero).tendsto.comp hq).div_const 2
      simpa using hh'
  rw [integral_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
  have hconst : (∫ _ : ℝ, Real.log η ∂μ) = Real.log η := by simp
  rw [← hconst, ← integral_sub (integrable_half_log_add_sq hlog hη.ne') (integrable_const _)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hquot : (x ^ 2 + η ^ 2) / η ^ 2 = x ^ 2 / η ^ 2 + 1 := by field_simp
  dsimp only
  rw [← hquot, Real.log_div (by positivity) (by positivity), Real.log_pow]
  ring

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
  have hbound := (convex_Ioo (0 : ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (ht : t ∈ Ioo (0 : ℝ) b) ↦
      (hasDerivAt_integral_half_log_add_sq hlog ht.1.ne').hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_of_nonneg]
      · exact (hinside ht).2
      · rw [im_resolventTransform]
        exact integral_nonneg fun x ↦ div_nonneg (by simpa using ht.1.le) (by positivity))
    hhalf ⟨hη.1, hη.2.trans hhalf.2⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hη.2), neg_sub] at hbound
  have hC : 0 ≤ C := by
    refine le_trans ?_ (hinside hhalf).2
    rw [im_resolventTransform]
    exact integral_nonneg fun _ ↦ div_nonneg (by simpa using hhalf.1.le) (by positivity)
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
      have hnorm (t : ℝ) : ‖(t : ℂ) * Complex.I - x‖ ^ 2 = x ^ 2 + t ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply, pow_two]
      simpa [F, ← hnorm, Real.log_pow, Real.log_abs] using
        Real.tendsto_log_norm_add_mul_I_sub 0 x hx
  have hmeas (t : ℝ) : AEStronglyMeasurable (F t) μ :=
    (measurable_half_log_add_sq t).aestronglyMeasurable
  have hlog' : Integrable Real.log μ := by
    let t (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
    have ht : Tendsto t atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    refine integrable_of_tendsto (G := fun n ↦ F (t n)) (hpoint.mono fun x hx ↦ hx.comp ht)
      (fun n ↦ hmeas (t n)) ?_
    obtain ⟨M, hM⟩ := exists_eventually_integrable_and_integral_norm_half_log_add_sq_le hlog h
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M))
      (liminf_le_of_frequently_le' ?_)
    apply Eventually.frequently
    filter_upwards [ht.eventually hM] with n hn
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hn.1]
    exact ENNReal.ofReal_le_ofReal hn.2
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
