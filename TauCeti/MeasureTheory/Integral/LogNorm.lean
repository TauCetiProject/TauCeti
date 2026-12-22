/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.SpecialFunctions.Log.PosLog

/-!
# Upper semicontinuity of the logarithmic integral

If `uₙ → v` in `L¹(μ)` and almost everywhere, and the integrals `∫ log ‖uₙ‖ dμ` are bounded below by
numbers `cₙ → c`, then `v` is nonzero almost everywhere, `log ‖v‖` is integrable, and
`c ≤ ∫ log ‖v‖ dμ` (`TauCeti.ae_ne_zero_and_integrable_log_norm_and_le_of_tendsto`).

The positive parts `log⁺ ‖uₙ‖` converge in `L¹(μ)`, because `log⁺` is `1`-Lipschitz
(`Real.lipschitzWith_posLog`), and Fatou's lemma applies to the negative parts
`log⁺ ‖uₙ‖⁻¹`, which tend to `∞` where `v` vanishes.
-/

public section

open Filter MeasureTheory Topology
open Real (log posLog posLog_nonneg posLog_le_abs posLog_sub_posLog_inv continuous_posLog)
open scoped ENNReal

namespace TauCeti

variable {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  {u : ℕ → α → E} {v : α → E}

/-- If `w` is integrable, then so is `log⁺ ‖w‖`. -/
private theorem integrable_posLog_norm {w : α → E} (hw : Integrable w μ) :
    Integrable (fun x ↦ posLog ‖w x‖) μ :=
  hw.norm.mono (continuous_posLog.comp_aestronglyMeasurable hw.1.norm) (.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg posLog_nonneg]
    exact posLog_le_abs _)

/-- The integral of `log⁺ ‖·‖` is continuous for convergence in `L¹(μ)`. -/
private theorem tendsto_integral_posLog_norm (hu : ∀ n, Integrable (u n) μ) (hv : Integrable v μ)
    (hlim : Tendsto (fun n ↦ eLpNorm (u n - v) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, posLog ‖u n x‖ ∂μ) atTop (𝓝 (∫ x, posLog ‖v x‖ ∂μ)) := by
  refine tendsto_integral_of_L1' _ (.of_forall fun n ↦ integrable_posLog_norm (hu n)) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun n ↦ eLpNorm_mono ((integrable_posLog_norm (hu n)).sub (integrable_posLog_norm hv)).1
      fun x ↦ ?_
  exact (by simpa [Real.dist_eq] using Real.lipschitzWith_posLog.dist_le_mul ‖u n x‖ ‖v x‖ :
    |posLog ‖u n x‖ - posLog ‖v x‖| ≤ |‖u n x‖ - ‖v x‖|).trans (abs_norm_sub_norm_le _ _)

/-- **Fatou's lemma for `log⁺ ‖uₙ‖⁻¹`**, which tends to `∞` where the limit `v` vanishes: if
`∫ log⁺ ‖uₙ‖⁻¹ dμ ≤ Bₙ → B`, then `v` is nonzero almost everywhere and
`∫ log⁺ ‖v‖⁻¹ dμ ≤ B`. -/
private theorem ae_ne_zero_and_lintegral_posLog_inv_le
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x)))
    (hne : ∀ n, ∀ᵐ x ∂μ, u n x ≠ 0) (hneg : ∀ n, Integrable (fun x ↦ posLog ‖u n x‖⁻¹) μ)
    {B : ℕ → ℝ} {B₀ : ℝ} (hB : Tendsto B atTop (𝓝 B₀))
    (hle : ∀ n, ∫ x, posLog ‖u n x‖⁻¹ ∂μ ≤ B n) :
    (∀ᵐ x ∂μ, v x ≠ 0) ∧ ∫⁻ x, ENNReal.ofReal (posLog ‖v x‖⁻¹) ∂μ ≤ ENNReal.ofReal B₀ := by
  set g : ℕ → α → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal (posLog ‖u n x‖⁻¹)
  have hgm (n : ℕ) : AEMeasurable (g n) μ := (hneg n).1.aemeasurable.ennreal_ofReal
  have hF : ∫⁻ x, liminf (g · x) atTop ∂μ ≤ ENNReal.ofReal B₀ := by
    refine (lintegral_liminf_le' hgm).trans ?_
    rw [← (ENNReal.tendsto_ofReal hB).liminf_eq]
    refine liminf_le_liminf (.of_forall fun n ↦ ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hneg n) (.of_forall fun _ ↦ posLog_nonneg)]
    exact ENNReal.ofReal_le_ofReal (hle n)
  have hv0 : ∀ᵐ x ∂μ, v x ≠ 0 := by
    filter_upwards [ae_lt_top' (.liminf hgm) (hF.trans_lt ENNReal.ofReal_lt_top).ne, hae,
      ae_all_iff.2 hne] with x hx hxlim hxne hx0
    refine hx.ne (ENNReal.tendsto_ofReal_atTop.comp ?_).liminf_eq
    have h0 : Tendsto (fun n ↦ ‖u n x‖) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa [hx0] using hxlim.norm,
        .of_forall fun n ↦ norm_pos_iff.2 (hxne n)⟩
    exact tendsto_atTop_mono (fun n ↦ (le_max_right 0 (log ‖u n x‖⁻¹)))
      (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h0))
  refine ⟨hv0, (lintegral_congr_ae ?_).trans_le hF⟩
  filter_upwards [hae, hv0] with x hx hx0
  exact (ENNReal.tendsto_ofReal ((continuous_posLog.tendsto _).comp
    (hx.norm.inv₀ (norm_ne_zero_iff.2 hx0)))).liminf_eq.symm

/-- **Upper semicontinuity of the logarithmic integral.** Let `uₙ → v` in `L¹(μ)` and almost
everywhere, with every `uₙ` nonzero almost everywhere and `log ‖uₙ‖` integrable. If
`cₙ ≤ ∫ log ‖uₙ‖ dμ` and `cₙ → c`, then `v` is nonzero almost everywhere, `log ‖v‖` is integrable,
and `c ≤ ∫ log ‖v‖ dμ`. -/
theorem ae_ne_zero_and_integrable_log_norm_and_le_of_tendsto
    (hu : ∀ n, Integrable (u n) μ) (hv : Integrable v μ)
    (hlim : Tendsto (fun n ↦ eLpNorm (u n - v) 1 μ) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x)))
    (hne : ∀ n, ∀ᵐ x ∂μ, u n x ≠ 0) (hlog : ∀ n, Integrable (fun x ↦ log ‖u n x‖) μ)
    {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) (hle : ∀ n, c n ≤ ∫ x, log ‖u n x‖ ∂μ) :
    (∀ᵐ x ∂μ, v x ≠ 0) ∧ Integrable (fun x ↦ log ‖v x‖) μ ∧ c₀ ≤ ∫ x, log ‖v x‖ ∂μ := by
  have hneg (n : ℕ) : Integrable (fun x ↦ posLog ‖u n x‖⁻¹) μ :=
    ((integrable_posLog_norm (hu n)).sub (hlog n)).congr (.of_forall fun x ↦ by
      simp [← posLog_sub_posLog_inv (x := ‖u n x‖)])
  -- the integrals of the negative parts are bounded by a convergent sequence
  have hBle (n : ℕ) : ∫ x, posLog ‖u n x‖⁻¹ ∂μ ≤ (∫ x, posLog ‖u n x‖ ∂μ) - c n := by
    have h : ∫ x, log ‖u n x‖ ∂μ = (∫ x, posLog ‖u n x‖ ∂μ) - ∫ x, posLog ‖u n x‖⁻¹ ∂μ := by
      rw [← integral_sub (integrable_posLog_norm (hu n)) (hneg n)]
      exact integral_congr_ae (.of_forall fun x ↦ posLog_sub_posLog_inv.symm)
    linarith [hle n]
  have hB := (tendsto_integral_posLog_norm hu hv hlim).sub hc
  have hB0 : 0 ≤ (∫ x, posLog ‖v x‖ ∂μ) - c₀ := ge_of_tendsto' hB fun n ↦
    (integral_nonneg fun _ ↦ posLog_nonneg).trans (hBle n)
  obtain ⟨hv0, hF⟩ := ae_ne_zero_and_lintegral_posLog_inv_le hae hne hneg hB hBle
  have hvneg : Integrable (fun x ↦ posLog ‖v x‖⁻¹) μ :=
    ⟨(continuous_posLog.measurable.comp_aemeasurable
      hv.1.norm.aemeasurable.inv).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ posLog_nonneg)).2
        (hF.trans_lt ENNReal.ofReal_lt_top)⟩
  have heq : (fun x ↦ log ‖v x‖) = fun x ↦ posLog ‖v x‖ - posLog ‖v x‖⁻¹ :=
    funext fun x ↦ posLog_sub_posLog_inv.symm
  refine ⟨hv0, heq ▸ (integrable_posLog_norm hv).sub hvneg, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hvneg (.of_forall fun _ ↦ posLog_nonneg),
    ENNReal.ofReal_le_ofReal_iff hB0] at hF
  rw [heq, integral_sub (integrable_posLog_norm hv) hvneg]
  linarith

end TauCeti
