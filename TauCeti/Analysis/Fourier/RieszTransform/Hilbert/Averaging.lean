/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.RandomizedInterval
public import TauCeti.Analysis.Fourier.Multiplier.Average
import TauCeti.Probability.Distributions.Steinhaus.Product

/-!
# Randomized averages of interval projections

A Hilbert multiplier bound controls finite randomized sums of weighted averages of interval
projections. Both endpoints and the complex weight may vary separately for each summand.
An integrable common majorant on the weights costs its integral, with no factor depending
on the number of intervals. Empty and overlapping intervals are allowed.

The estimate supplies the integration step in localized multiplier estimates: the weights
can be derivatives of scalar cutoffs, and the intervals can depend on the integration
parameter and the frequency band. Independent uniform phases give contraction with constant
one, while Minkowski's inequality passes the estimate to the averaged symbols.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Lemmas 5.3.21–5.3.23.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {ι α X : Type*} [Fintype ι] [MeasurableSpace α]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {μ : Measure α} [SFinite μ]
  {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  {p : ℝ≥0∞} {C : ℝ≥0}

/-- Weighted averages of independently varying interval projections obey the same randomized
Hilbert bound, multiplied by the integral of a common weight majorant. This holds on the
full inverse Fourier core for `1 ≤ p ≤ ∞`, without a UMD assumption on the Banach fibre.
The weight bound is only required almost everywhere in the parameter. -/
theorem FourierMultiplierBound.randomized_integral_intervalProjection_le
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p)
    (a b : ι → α → ℝ) (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    (k : ι → α → ℂ) (hk : ∀ i, Measurable (k i))
    (B : α → ℝ≥0) (hB : Integrable (fun t ↦ (B t : ℝ)) μ)
    (hkB : ∀ᵐ t ∂μ, ∀ i, ‖k i t‖ ≤ B t)
    (g : ι → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦
        (∫ t, k i t • intervalProjectionSymbol X (a i t) (b i t) ξ ∂μ) (g i ξ)) z.1) p
      (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
      C * (∫⁻ t, (B t : ℝ≥0∞) ∂μ) *
        eLpNorm (fun z : ℝ × (ι → Circle) ↦
          ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
          (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
  classical
  let m (i : ι) (t : α) (ξ : ℝ) := k i t • intervalProjectionSymbol X (a i t) (b i t) ξ
  have hm (i : ι) : StronglyMeasurable (Function.uncurry (m i)) := by
    have hs : MeasurableSet {z : α × ℝ | a i z.1 < z.2 ∧ z.2 < b i z.1} :=
      (measurableSet_lt ((ha i).comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd ((hb i).comp measurable_fst))
    simpa only [m, Function.uncurry_def, intervalProjectionSymbol_apply, Pi.smul_def',
      Function.comp_def] using
      (((hk i).comp measurable_fst).stronglyMeasurable.smul
        ((stronglyMeasurable_const (b := ContinuousLinearMap.id ℂ X)).ite hs
          (stronglyMeasurable_const (b := (0 : X →L[ℂ] X)))))
  have hmB (i : ι) : ∀ᵐ z ∂μ.prod volume, ‖m i z.1 z.2‖ ≤ B z.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hkB] with z hz
    simp only [m, norm_smul, intervalProjectionSymbol_apply]
    split_ifs
    · exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)).trans
        (by simpa using hz i)
    · simp
  have hslice : ∀ᵐ t ∂μ,
      eLpNorm (fun z : ℝ × (ι → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ m i t ξ (g i ξ)) z.1) p
        (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
      (B t : ℝ≥0∞) * (C * eLpNorm (fun z : ℝ × (ι → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
        (volume.prod (Measure.pi fun _ : ι ↦ ν))) := by
    filter_upwards [hkB] with t ht
    have hi (i : ι) :=
      (isFourierSymbol_intervalProjectionSymbol (X := X) (a i t) (b i t)).integrable_apply (hg i)
    simpa only [m, FunLike.coe_smul, Pi.smul_apply, ← Pi.smul_def,
      Real.fourierInv_const_smul, smul_smul, mul_comm] using
      ((independentPhases_pi (ι := ι) ν).eLpNorm_sum_mul_smul_prod_le hp
        (fun i ↦ 𝓕⁻ (fun ξ ↦ intervalProjectionSymbol X (a i t) (b i t) ξ (g i ξ)))
        (fun i ↦ (hi i).continuous_fourierInv.aestronglyMeasurable) ht).trans
        (mul_le_mul_right (h.randomized_intervalProjection_le hp (fun i ↦ a i t)
          (fun i ↦ b i t) g hg hgp) _)
  have hmeas : AEMeasurable (fun t ↦ (B t : ℝ≥0∞)) μ := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hB.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  refine (eLpNorm_sum_fourierInv_integral_symbol_apply_le hp m hm
    (fun _ t ↦ B t) (fun _ ↦ hB) hmB g hg hslice).trans_eq ?_
  rw [lintegral_mul_const'' _ hmeas]
  ac_rfl

end TauCeti
