/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.TestFunctionDensity
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Function.Lp.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Integral.Bochner.OperatorField

/-!
# Testing Fourier multiplier estimates on Schwartz data

For an essentially bounded, operator-norm Bochner measurable symbol, an estimate on Schwartz
frequency data extends to every integrable datum whose inverse transform lies in `Lᵖ`, for
`1 ≤ p < ∞`. Joint density controls the frequency data in `L¹` and their inverse transforms in
`Lᵖ`; continuity of the inverse Fourier integral and Fatou's lemma pass the estimate to the limit.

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

end TauCeti
