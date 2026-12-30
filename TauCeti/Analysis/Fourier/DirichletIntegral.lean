/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.JordanTest
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.BoundedVariation.OneDimensional.Integrable
import TauCeti.Analysis.BoundedVariation.OneDimensional.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Topology.Algebra.Order.Group
import TauCeti.Topology.EMetricSpace.BoundedVariation.OneSidedLimits

/-!
# A quantitative Jordan test

For an integrable function of bounded variation on the line, the Dirichlet integral recovers
the mean of the one-sided limits. The finite-frequency error in
`BoundedVariationOn.norm_dirichletKernel_integral_sub_mean_le` separates variation within
distance `δ` on either side of the point from a tail cost proportional to `1 / (T δ)`.
Both local intervals exclude the point itself, so the estimate works at jumps.

The local estimate is the one in `TauCeti.Analysis.Fourier.JordanTest`. For the tail we use
the second mean value bound with the sine integral remainder (NIST DLMF §6.2.19 and
§6.12(ii), see `Real.abs_sineIntegral_sub_le`).
-/

public section

open MeasureTheory Set Filter Real
open scoped Topology

namespace BoundedVariationOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {δ T : ℝ}

/-- The tail of the Dirichlet integral of a function vanishing at infinity is controlled
by its variation on the tail alone. -/
theorem norm_integral_Ioi_sin_mul_div_smul_le (hf : BoundedVariationOn f (Ici δ))
    (hlim : Tendsto f atTop (𝓝 0)) (hδ : 0 < δ) (hT : 0 < T) :
    ‖∫ v in Ioi δ, (sin (T * v) / v) • f v‖ ≤
      2 / (T * δ) * (eVariationOn f (Ici δ)).toReal := by
  by_cases hi : IntegrableOn (fun v ↦ (sin (T * v) / v) • f v) (Ioi δ)
  swap
  · rw [integral_undef hi, norm_zero]
    positivity
  have hb := (hlim.norm.add_const (eVariationOn f (Ici δ)).toReal).const_mul (2 / (T * δ))
  rw [norm_zero, zero_add] at hb
  refine le_of_tendsto_of_tendsto
    (intervalIntegral_tendsto_integral_Ioi δ hi tendsto_id).norm hb ?_
  filter_upwards [Ici_mem_atTop δ] with R hR
  have hs : Icc δ R ⊆ Ici δ := Icc_subset_Ici_self
  have hp (x : ℝ) (hx : x ∈ Icc δ R) : |∫ v in δ..x, sin (T * v) / v| ≤ 2 / (T * δ) := by
    rw [integral_sin_mul_div_eq_sub]
    exact abs_sineIntegral_sub_le (by positivity) (mul_le_mul_of_nonneg_left hx.1 hT.le)
  exact ((hf.mono hs).norm_intervalIntegral_smul_le hR
    (intervalIntegrable_sin_mul_div T δ R) hp).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right
        (ENNReal.toReal_mono hf (eVariationOn.mono f hs)) _) (by positivity))

variable [CompleteSpace E]

private theorem half_error (hf : BoundedVariationOn f univ) (hi : Integrable f)
    (hk : Integrable fun v ↦ (sin (T * v) / v) • f v)
    {l : E} (hl : Tendsto f (𝓝[>] 0) (𝓝 l)) (hδ : 0 < δ) (hT : 0 < T) :
    ‖(∫ v in Ioi (0 : ℝ), (sin (T * v) / v) • f v) - (π / 2) • l‖ ≤
      4 * sineIntegral π * (eVariationOn f (Ioc 0 δ)).toReal +
        4 * (eVariationOn f univ).toReal / (T * δ) := by
  have hlocal := (hf.mono (subset_univ _)).norm_integral_sin_mul_div_smul_sub_le hδ hl T
  have hnorm : ‖l‖ ≤ (eVariationOn f univ).toReal :=
    le_of_tendsto hl.norm (.of_forall (hf.norm_le_eVariationOn_of_integrable hi))
  have hmass : ‖(sineIntegral (T * δ) - π / 2) • l‖ ≤
      2 / (T * δ) * (eVariationOn f univ).toReal := by
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul (abs_pi_div_two_sub_sineIntegral_le (by positivity)) hnorm
      (norm_nonneg _) (by positivity)
  have htail := ((hf.mono (subset_univ (Ici δ))).norm_integral_Ioi_sin_mul_div_smul_le
    (hf.tendsto_atTop_zero_of_integrable hi) hδ hT).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hf
        (eVariationOn.mono f (subset_univ _))) (by positivity))
  rw [← intervalIntegral.integral_interval_add_Ioi hk.integrableOn
    (hk.integrableOn (s := Ioi δ))]
  rw [show ∀ a b : E, a + b - (π / 2) • l =
      a - sineIntegral (T * δ) • l + (sineIntegral (T * δ) - π / 2) • l + b by
        intro a b; rw [sub_smul]; abel]
  refine norm_add₃_le.trans ((add_le_add (add_le_add hlocal hmass) htail).trans ?_)
  exact le_of_eq (by ring)

private theorem translated_half_error (hf : BoundedVariationOn f univ)
    {φ : ℝ → ℝ} {s : Set ℝ} {l : E} (hl : Tendsto (f ∘ φ) (𝓝[>] 0) (𝓝 l))
    (hφ : Integrable (f ∘ φ)) (hk : Integrable fun v ↦ (sin (T * v) / v) • f (φ v))
    (hδ : 0 < δ) (hT : 0 < T)
    (hglobal : eVariationOn (f ∘ φ) univ ≤ eVariationOn f univ)
    (hlocal : eVariationOn (f ∘ φ) (Ioc 0 δ) ≤ eVariationOn f s) :
    ‖(∫ v in Ioi (0 : ℝ), (sin (T * v) / v) • f (φ v)) - (π / 2) • l‖ ≤
      4 * π * (eVariationOn f s).toReal + 4 * (eVariationOn f univ).toReal / (T * δ) := by
  have hb : BoundedVariationOn (f ∘ φ) univ := ne_top_of_le_ne_top hf hglobal
  refine (half_error hb hφ hk hl hδ hT).trans ?_
  have := sineIntegral_pi_nonneg
  gcongr
  · exact sineIntegral_pi_le_pi
  · exact hf.mono (subset_univ _)

/-- **Windowed error in Jordan inversion.** At frequency `T > 0`, the Dirichlet integral
differs from the mean of the one-sided limits by at most four times the sum of the two
local variations and the total variation divided by `T δ`. The window radius `δ > 0`
can be chosen independently at each point and frequency. -/
theorem norm_dirichletKernel_integral_sub_mean_le (hf : BoundedVariationOn f univ)
    (hi : Integrable f) (x : ℝ) (hδ : 0 < δ) (hT : 0 < T) :
    ‖(∫ v, (sin (T * v) / (π * v)) • f (x - v)) -
        (2 : ℝ)⁻¹ • (Function.leftLim f x + Function.rightLim f x)‖ ≤
      4 * ((eVariationOn f (Ioc x (x + δ))).toReal +
        (eVariationOn f (Ico (x - δ) x)).toReal + (eVariationOn f univ).toReal / (T * δ)) := by
  have hk : Integrable fun v ↦ (sin (T * v) / v) • f (x - v) := by
    refine (hi.comp_sub_left x).bdd_smul |T| (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with v hv
    rw [Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.mpr (show v ≠ 0 from hv)), ← abs_mul]
    exact abs_sin_le_abs
  have hsub : Antitone (x - ·) := fun _ _ h ↦ sub_le_sub_left h x
  have hadd : Monotone (x + ·) := fun _ _ h ↦ add_le_add_right h x
  have hleft := translated_half_error hf (φ := (x - ·)) (s := Ico (x - δ) x)
    ((hf.tendsto_leftLim_of_mem_nhdsLT (x := x) univ_mem).comp
      (by rw [Tendsto, map_subLeft_nhdsGT, sub_zero] : Tendsto (x - ·) (𝓝[>] 0) (𝓝[<] x)))
    (hi.comp_sub_left x) hk hδ hT
    (eVariationOn.comp_le_of_antitoneOn f _ (hsub.antitoneOn _) (mapsTo_univ _ _))
    (eVariationOn.comp_le_of_antitoneOn f _ (hsub.antitoneOn _) fun v hv ↦
      ⟨hsub hv.2, sub_lt_self _ hv.1⟩)
  have hright := translated_half_error hf (φ := (x + ·)) (s := Ioc x (x + δ))
    ((hf.tendsto_rightLim_of_mem_nhdsGT univ_mem).comp (TauCeti.tendsto_const_add_nhdsGT_zero x))
    (hi.comp_add_left x)
    (by simpa only [mul_neg, sin_neg, neg_div_neg_eq, sub_neg_eq_add] using hk.comp_neg) hδ hT
    (eVariationOn.comp_le_of_monotoneOn f _ (hadd.monotoneOn _) (mapsTo_univ _ _))
    (eVariationOn.comp_le_of_monotoneOn f _ (hadd.monotoneOn _) fun v hv ↦
      ⟨lt_add_of_pos_right _ hv.1, hadd hv.2⟩)
  have hscale (v : ℝ) : sin (T * v) / (π * v) = π⁻¹ * (sin (T * v) / v) := by
    ring
  have hhalf : (2 : ℝ)⁻¹ = π⁻¹ * (π / 2) := by field_simp
  simp_rw [hscale, mul_smul]
  rw [integral_smul, integral_eq_setIntegral_Ioi_add_comp_neg hk,
    integral_add hk.integrableOn hk.comp_neg.integrableOn]
  -- Use the same normalization for the two half-line integrals and their limiting masses.
  rw [hhalf, mul_smul, ← smul_sub, smul_add (π / 2), add_sub_add_comm]
  rw [norm_smul, norm_inv, norm_of_nonneg pi_pos.le]
  simp only [mul_neg, sin_neg, neg_div_neg_eq, sub_neg_eq_add]
  rw [inv_mul_le_iff₀ pi_pos]
  refine (norm_add_le _ _).trans ((add_le_add hleft hright).trans ?_)
  have hcost := mul_le_mul_of_nonneg_right two_le_pi
    (show 0 ≤ (eVariationOn f univ).toReal / (T * δ) by positivity)
  simp only [div_eq_mul_inv] at hcost ⊢
  linarith only [hcost]

end BoundedVariationOn
