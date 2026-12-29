/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Frullani's integral for a cutoff

Let `g : ℝ → ℝ` be continuous on `(0, ∞)`, equal to one near `0` and to zero near `∞`. For
`r > 0` the integrand `ρ⁻¹ (g ρ - g (r ρ))` vanishes near `0` and near `∞`, so it is integrable on
`(0, ∞)`, and Mathlib's `Frullani.integral_Ioi_eq` evaluates its integral as `log r`. This is the
logarithm in the scaling of a cutoff function, which appears when a distribution is renormalized by
a cutoff.

Integrating along rays in polar coordinates gives the version in a real normed space `E` of
dimension `d`: if `w` is a cutoff on `E` equal to one near the origin and `f` is homogeneous of
degree `-d`, then `∫ (w x - w (r x)) f x dx = log r ∫ f dσ`, provided that `(w x - w (r x)) f x` is
integrable. Here `σ` is the measure on the unit sphere.

## Main results

* `TauCeti.integral_Ioi_inv_mul_sub_comp_mul_eq_log`: `∫₀^∞ (g ρ - g (r ρ)) dρ / ρ = log r`.
* `TauCeti.integral_sub_comp_smul_smul_eq_log_smul`: the integral `∫ (w x - w (r x)) f x dx` is
  `log r ∫ f dσ`, provided that its integrand is integrable.
-/

public section

open Filter MeasureTheory Metric Module Set
open scoped Topology

namespace TauCeti

/-- **Frullani's integral for a cutoff.** If `g : ℝ → ℝ` is continuous on `(0, ∞)`, equal to one
near `0` on the right and zero near `∞`, then `∫₀^∞ (g ρ - g (r ρ)) dρ / ρ = log r` for `r > 0`. -/
theorem integral_Ioi_inv_mul_sub_comp_mul_eq_log {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0))
    (hg0 : ∀ᶠ ρ in 𝓝[>] 0, g ρ = 1) (hg1 : ∀ᶠ ρ in atTop, g ρ = 0) {r : ℝ} (hr : 0 < r) :
    ∫ ρ in Ioi 0, ρ⁻¹ * (g ρ - g (r * ρ)) = Real.log r := by
  have hint : IntegrableOn (fun ρ ↦ ρ⁻¹ * (g ρ - g (r * ρ))) (Ioi 0) := by
    have hr0 : Tendsto (fun ρ ↦ r * ρ) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_nhdsWithin_of_forall fun ρ (hρ : 0 < ρ) ↦ mul_pos hr hρ)
      simpa using ((continuous_const_mul r).tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, hδ, hball⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hg0.and (hr0.eventually hg0))
    obtain ⟨R, hR⟩ := eventually_atTop.1 (hg1.and
      ((tendsto_id.const_mul_atTop hr).eventually hg1))
    -- The integrand is supported in `[δ, R]`.
    have hpos : Icc δ R ⊆ Ioi 0 := fun ρ hρ ↦ (mem_Ioi.1 hδ).trans_le hρ.1
    have hc : ContinuousOn (fun ρ ↦ ρ⁻¹ * (g ρ - g (r * ρ))) (Icc δ R) :=
      (continuousOn_inv₀.mono fun ρ hρ ↦ (hpos hρ).ne').mul ((hg.mono hpos).sub
        (hg.comp (continuousOn_const.mul continuousOn_id)
          fun ρ hρ ↦ mul_pos hr (hpos hρ)))
    refine hc.integrableOn_Icc.of_forall_sdiff_eq_zero measurableSet_Ioi
      fun ρ (hρ : ρ ∈ Ioi 0 \ Icc δ R) ↦ ?_
    rcases lt_or_ge ρ δ with h | h
    · have h' := hball ⟨hρ.1, h⟩
      rw [h'.1, h'.2, sub_self, mul_zero]
    · have h' := hR ρ (not_lt.1 fun hlt ↦ hρ.2 ⟨h, hlt.le⟩)
      simp only [id] at h'
      rw [h'.1, h'.2, sub_self, mul_zero]
  have h := Frullani.integral_Ioi_eq (f := g) (a := 1) (b := r) (L := 1) (R := 0)
    (hg.locallyIntegrableOn measurableSet_Ioi) one_pos hr
    (tendsto_const_nhds.congr' (hg0.mono fun _ h ↦ h.symm))
    (tendsto_const_nhds.congr' (hg1.mono fun _ h ↦ h.symm)) (by simpa using hint)
  simpa using h

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → F} {w : E → ℝ}

/-- **The logarithm in the scaling of a function of critical homogeneity.** Let `f` be homogeneous
of degree `-d` on a space of dimension `d`, and let `w` be a cutoff equal to one near the origin.
Then `∫ (w x - w (r x)) f x dx = log r ∫ f dσ`, provided that `(w x - w (r x)) f x` is integrable.
The last integral is over the unit sphere. -/
theorem integral_sub_comp_smul_smul_eq_log_smul (hw : Continuous w) (hwc : HasCompactSupport w)
    (hw1 : ∀ᶠ x in 𝓝 0, w x = 1)
    (hf : ∀ r : ℝ, 0 < r → ∀ x ≠ 0, f (r • x) = r ^ (-finrank ℝ E : ℝ) • f x) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun x ↦ (w x - w (r • x)) • f x) μ) :
    ∫ x, (w x - w (r • x)) • f x ∂μ =
      Real.log r • ∫ u : sphere (0 : E) 1, f u ∂μ.toSphere := by
  by_cases hF : CompleteSpace F
  swap
  · simp [integral_of_not_completeSpace hF]
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : IsEmpty (sphere (0 : E) 1) :=
      ⟨fun u ↦ ne_zero_of_mem_unit_sphere u (Subsingleton.elim _ _)⟩
    simp [fun x : E ↦ Subsingleton.elim (r • x) x, integral_of_isEmpty]
  rw [integral_eq_integral_toSphere_integral_Ioi _ hint, ← integral_smul]
  congr with u
  have hu0 : (u : E) ≠ 0 := ne_zero_of_mem_unit_sphere u
  have hd : 0 < finrank ℝ E := finrank_pos
  have hlim : Tendsto (fun ρ : ℝ ↦ ρ • (u : E)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun ρ : ℝ ↦ ρ • (u : E) := by fun_prop
    simpa using hc.tendsto 0
  have hg1 : ∀ᶠ ρ : ℝ in atTop, w (ρ • (u : E)) = 0 := by
    obtain ⟨R, hR⟩ := hwc.isCompact.isBounded.subset_closedBall 0
    filter_upwards [eventually_gt_atTop (max R 0)] with ρ hρ
    refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
    have := mem_closedBall_zero_iff.1 (hR h)
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg ((le_max_right _ _).trans hρ.le)] at this
    exact absurd ((le_max_left _ _).trans_lt hρ) this.not_gt
  rw [← (integral_Ioi_inv_mul_sub_comp_mul_eq_log (g := fun ρ ↦ w (ρ • (u : E)))
    (by fun_prop) ((hlim.eventually hw1).filter_mono nhdsWithin_le_nhds) hg1 hr),
    ← integral_smul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ ?_
  have hpow : ρ ^ (finrank ℝ E - 1) * ρ ^ (-finrank ℝ E : ℝ) = ρ⁻¹ := by
    rw [Real.rpow_neg hρ.le, Real.rpow_natCast, ← div_eq_mul_inv, div_eq_iff (by positivity),
      inv_mul_eq_div, eq_div_iff hρ.ne', pow_sub_one_mul hd.ne']
  rw [hf ρ hρ _ hu0, smul_smul r ρ, smul_smul, smul_smul, ← hpow]
  congr 1
  ring

end TauCeti
