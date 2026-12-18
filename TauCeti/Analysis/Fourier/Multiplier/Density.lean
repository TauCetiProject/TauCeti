/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Basic
public import TauCeti.Analysis.Fourier.TestFunctionDensity
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Testing Fourier multiplier estimates on Schwartz data and on test functions

For a Fourier symbol and `1 ≤ p < ∞`, an estimate tested on the Fourier transforms `𝓕 φ` of
smooth compactly supported functions `φ` extends to every integrable datum whose inverse transform
lies in `Lᵖ` (`TauCeti.eLpNorm_fourierInv_clm_apply_le_of_forall_contDiff_hasCompactSupport`).
Joint density controls the frequency data in `L¹` and their inverse transforms in `Lᵖ`; continuity
of the inverse Fourier integral and Fatou's lemma pass the estimate to the limit.

Every such `𝓕 φ` is a Schwartz function, so for an essentially bounded, operator-norm Bochner
measurable symbol an estimate on all Schwartz frequency data extends in the same way
(`TauCeti.eLpNorm_fourierInv_clm_apply_le_of_forall_schwartzMap`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§5.2–5.3.
-/

public section

open MeasureTheory ContinuousLinearMap Filter
open scoped ENNReal NNReal FourierTransform SchwartzMap Topology

namespace TauCeti

variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- An estimate on the Fourier transforms `𝓕 φ` of smooth compactly supported functions `φ`
extends to the full inverse Fourier core, for a Fourier symbol and `1 ≤ p < ∞`. -/
theorem eLpNorm_fourierInv_clm_apply_le_of_forall_contDiff_hasCompactSupport {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) {m : V → X →L[ℂ] Y} (hm : IsFourierSymbol volume m) {C : ℝ≥0}
    (hS : ∀ φ : V → X, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (𝓕 φ ξ))) p volume ≤ (C : ℝ≥0∞) * eLpNorm φ p volume)
    {v : V → X} (hv : Integrable v) (hvp : MemLp (𝓕⁻ v) p volume) :
    eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (v ξ))) p volume ≤ (C : ℝ≥0∞) * eLpNorm (𝓕⁻ v) p volume := by
  obtain ⟨⟨B, hB⟩, _⟩ := isFourierSymbol_iff.mp hm
  choose φ hφd hφc hφε using fun j : ℕ ↦
    hv.exists_contDiff_hasCompactSupport_eLpNorm_sub_fourier_add_eLpNorm_fourierInv_sub_lt hp hvp
      (ε := (j : ℝ≥0∞)⁻¹) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top j))
  have hint (j : ℕ) : Integrable (𝓕 (φ j)) := by
    rw [← funext ((hφc j).toSchwartzMap_toFun (hφd j)), ← SchwartzMap.fourier_coe]
    exact (𝓕 ((hφc j).toSchwartzMap (hφd j)) : 𝓢(V, X)).integrable
  have h1 : Tendsto (fun j ↦ eLpNorm (v - 𝓕 (φ j)) 1 volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ zero_le) fun j ↦ le_self_add.trans (hφε j).le
  have hpv : Tendsto (fun j ↦ eLpNorm (𝓕⁻ v - φ j) p volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ zero_le) fun j ↦ le_add_self.trans (hφε j).le
  -- The multiplied frequency data converge in `L¹`, so their inverse transforms converge pointwise.
  have hD : Tendsto (fun j ↦ eLpNorm ((fun ξ ↦ m ξ (𝓕 (φ j) ξ)) - fun ξ ↦ m ξ (v ξ)) 1 volume)
      atTop (𝓝 0) := by
    have hle (j : ℕ) : eLpNorm ((fun ξ ↦ m ξ (𝓕 (φ j) ξ)) - fun ξ ↦ m ξ (v ξ)) 1 volume ≤
        ENNReal.ofReal B * eLpNorm (v - 𝓕 (φ j)) 1 volume := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hm.integrable_apply (hint j)).sub
        (hm.integrable_apply hv)).aestronglyMeasurable (hB.mono fun ξ hξ ↦ ?_) 1
      rw [Pi.sub_apply, ← map_sub, Pi.sub_apply, ← norm_neg, ← map_neg, neg_sub]
      exact (m ξ).le_of_opNorm_le hξ _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hle
    simpa using ENNReal.Tendsto.const_mul h1 (.inr ENNReal.ofReal_ne_top)
  have hL := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _
    (fun j ↦ memLp_one_iff_integrable.2 (hm.integrable_apply (hint j))) _
    (memLp_one_iff_integrable.2 (hm.integrable_apply hv))).2 hD
  have hF := (Real.Lp.fourierTransformInvCLM V Y).continuous.tendsto _ |>.comp hL
  have hpoint (x : V) : Tendsto (fun j ↦ 𝓕⁻ (fun ξ ↦ m ξ (𝓕 (φ j) ξ)) x) atTop
      (𝓝 (𝓕⁻ (fun ξ ↦ m ξ (v ξ)) x)) := by
    simpa only [Function.comp_def, Real.Lp.fourierTransformInvCLM_apply,
      Real.Lp.fourierTransformInv_toLp]
      using (continuous_eval_const x).tendsto _ |>.comp hF
  have hnorm : Tendsto (fun j ↦ eLpNorm (φ j) p volume) atTop
      (𝓝 (eLpNorm (𝓕⁻ v) p volume)) := by
    have ht := tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (Y := (0 : V → X)) hpv
    simpa only [sub_zero] using ht
  exact (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun j ↦ (hm.integrable_apply (hint j)).continuous_fourierInv.aestronglyMeasurable) _
    (hm.integrable_apply hv).continuous_fourierInv.aestronglyMeasurable (.of_forall hpoint)).trans
      ((liminf_le_liminf (.of_forall fun j ↦ hS (φ j) (hφd j) (hφc j))).trans_eq
        (ENNReal.Tendsto.const_mul hnorm (.inr ENNReal.coe_ne_top)).liminf_eq)

/-- An estimate on Schwartz frequency data extends to the full inverse Fourier core. -/
theorem eLpNorm_fourierInv_clm_apply_le_of_forall_schwartzMap {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) {m : V → X →L[ℂ] Y}
    (hm : AEStronglyMeasurable m) {B : ℝ} (hb : ∀ᵐ ξ, ‖m ξ‖ ≤ B) {C : ℝ≥0}
    (hS : ∀ s : 𝓢(V, X), eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (s ξ))) p volume ≤
      (C : ℝ≥0∞) * eLpNorm (𝓕⁻ (s : V → X)) p volume)
    {v : V → X} (hv : Integrable v) (hvp : MemLp (𝓕⁻ v) p volume) :
    eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (v ξ))) p volume ≤ (C : ℝ≥0∞) * eLpNorm (𝓕⁻ v) p volume := by
  refine eLpNorm_fourierInv_clm_apply_le_of_forall_contDiff_hasCompactSupport hp
    (isFourierSymbol_iff.mpr ⟨⟨B, hb⟩, fun x ↦
      (ContinuousLinearMap.apply ℂ Y x).continuous.comp_aestronglyMeasurable hm⟩)
    (fun φ hφd hφc ↦ ?_) hv hvp
  have h := hS (𝓕 (hφc.toSchwartzMap hφd))
  rwa [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq,
    funext (hφc.toSchwartzMap_toFun hφd), SchwartzMap.fourier_coe,
    funext (hφc.toSchwartzMap_toFun hφd)] at h

end TauCeti
