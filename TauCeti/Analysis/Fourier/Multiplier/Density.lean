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
import TauCeti.MeasureTheory.Function.Lp.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Integral.Bochner.OperatorField

/-!
# Testing Fourier multiplier estimates on Schwartz data and on test functions

For an essentially bounded, operator-norm Bochner measurable symbol, an estimate on Schwartz
frequency data extends to every integrable datum whose inverse transform lies in `Lᵖ`, for
`1 ≤ p < ∞`. Joint density controls the frequency data in `L¹` and their inverse transforms in
`Lᵖ`; continuity of the inverse Fourier integral and Fatou's lemma pass the estimate to the limit.

The same argument applies to a Fourier symbol, whose fixed-vector orbits need only be strongly
measurable, tested on the Fourier transforms `𝓕 φ` of smooth compactly supported functions `φ`
(`TauCeti.eLpNorm_fourierInv_clm_apply_le_of_forall_contDiff_hasCompactSupport`): such `φ` are
jointly dense as well.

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

/-- An estimate on Schwartz frequency data extends to the full inverse Fourier core. -/
theorem eLpNorm_fourierInv_clm_apply_le_of_forall_schwartzMap {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) {m : V → X →L[ℂ] Y}
    (hm : AEStronglyMeasurable m) {B : ℝ} (hb : ∀ᵐ ξ, ‖m ξ‖ ≤ B) {C : ℝ≥0}
    (hS : ∀ s : 𝓢(V, X), eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (s ξ))) p volume ≤
      (C : ℝ≥0∞) * eLpNorm (𝓕⁻ (s : V → X)) p volume)
    {v : V → X} (hv : Integrable v) (hvp : MemLp (𝓕⁻ v) p volume) :
    eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (v ξ))) p volume ≤ (C : ℝ≥0∞) * eLpNorm (𝓕⁻ v) p volume := by
  obtain ⟨s, h1, hpv⟩ := hv.exists_schwartzMap_tendsto_eLpNorm_sub_and_fourierInv_sub hp hvp
  have hmTop : MemLp m ∞ := memLp_top_of_bound hm B hb
  have hdata (f : V → X) (hf : Integrable f) : Integrable (fun ξ ↦ m ξ (f ξ)) :=
    hf.clm_apply_of_forall
      (fun x ↦ (ContinuousLinearMap.apply ℂ Y x).continuous.comp_aestronglyMeasurable hm) hb
  have hD := (ContinuousLinearMap.id ℂ (X →L[ℂ] Y)).tendsto_eLpNorm_bilin_sub
    (p := ∞) (q := 1) (r := 1) (f := fun _ : ℕ ↦ m)
    (g := fun n ↦ (s n : V → X)) hmTop (memLp_one_iff_integrable.2 hv)
    (by simp) h1
  have hL := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _
    (fun n ↦ memLp_one_iff_integrable.2 (hdata _ (s n).integrable)) _
    (memLp_one_iff_integrable.2 (hdata v hv))).2 hD
  have hF := (Real.Lp.fourierTransformInvCLM V Y).continuous.tendsto _ |>.comp hL
  have hpoint (x : V) : Tendsto (fun n ↦ 𝓕⁻ (fun ξ ↦ m ξ (s n ξ)) x) atTop
      (𝓝 (𝓕⁻ (fun ξ ↦ m ξ (v ξ)) x)) := by
    simpa only [Function.comp_def, Real.Lp.fourierTransformInvCLM_apply,
      Real.Lp.fourierTransformInv_toLp]
      using (continuous_eval_const x).tendsto _ |>.comp hF
  have hnorm : Tendsto (fun n ↦ eLpNorm (𝓕⁻ (s n : V → X)) p volume) atTop
      (𝓝 (eLpNorm (𝓕⁻ v) p volume)) := by
    have ht := tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (Y := (0 : V → X))
      (by simpa only [eLpNorm_sub_comm] using hpv)
    simpa only [sub_zero] using ht
  exact (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n ↦ (hdata _ (s n).integrable).continuous_fourierInv.aestronglyMeasurable) _
    (hdata v hv).continuous_fourierInv.aestronglyMeasurable (.of_forall hpoint)).trans
      ((liminf_le_liminf (.of_forall fun n ↦ hS (s n))).trans_eq
        (ENNReal.Tendsto.const_mul hnorm (.inr ENNReal.coe_ne_top)).liminf_eq)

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

end TauCeti
