/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Rectangle.Randomized
public import TauCeti.Analysis.Normed.Module.SteinhausSum.Lp
public import TauCeti.Analysis.Fourier.Multiplier.Average

/-!
# Operator-valued averages of randomized rectangular projections

Rademacher-bounded operator coefficients can be composed with rectangular frequency
projections before or after taking the projection. A line Hilbert bound on either the input
or output fibre suffices: the randomized estimate costs the Rademacher bound times the
dimension-th power of that Hilbert bound. Integrating such coefficients and rectangles
against a parameter measure costs the integral of the common Rademacher bounds.

These estimates are the integration step for mixed-derivative localization of
operator-valued symbols: face parameters may determine both the operator coefficient and
the rectangle. The rectangles may overlap, have unrelated side lengths, or be empty.
Independent uniform phases are used throughout, and the constants do not depend on the
number of projections. The parameter measure may be infinite.

The coefficient estimates use `TauCeti.RadBound.eLpNorm_sum_apply_prod_le` and
`TauCeti.FourierMultiplierBound.randomized_rectangleProjection_le`; their parameter
integrals use `TauCeti.eLpNorm_sum_fourierInv_integral_symbol_apply_le`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 5.5.10.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {d ι X Y : Type*} [Fintype d] [Fintype ι]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  {p : ℝ≥0∞} {C K : ℝ≥0}

/-- Rademacher-bounded operator coefficients following arbitrary rectangular projections
cost the Rademacher bound times the dimension-th power of the input Hilbert bound. -/
theorem RadBound.randomized_rectangleProjection_le
    {s : Set (X →L[ℂ] Y)} (hA : RadBound p.toReal s K)
    (hX : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (A : ι → X →L[ℂ] Y) (hAs : ∀ i, A i ∈ s)
    (a b : ι → d → ℝ) (g : ι → EuclideanSpace ℝ d → X)
    (hg : ∀ i, Integrable (g i)) (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ A i (rectangleProjectionSymbol X (a i) (b i) ξ (g i ξ))) z.1) p
      (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      (K * C ^ Fintype.card d : ℝ≥0) * eLpNorm
        (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦
          ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
        (volume.prod (Measure.pi fun _ ↦ ν)) := by
  have hi (i : ι) :=
    (isFourierSymbol_rectangleProjectionSymbol (X := X) (a i) (b i)).integrable_apply (hg i)
  simp_rw [(A _).fourierInv_comp (hi _)]
  have h := hA.eLpNorm_sum_apply_prod_le (ν := ν) (σ := volume) A hAs
    (fun i ↦ 𝓕⁻ (fun ξ ↦ rectangleProjectionSymbol X (a i) (b i) ξ (g i ξ)))
    (fun i ↦ (hi i).continuous_fourierInv.aestronglyMeasurable)
  rw [ENNReal.ofReal_toReal hp_top] at h
  exact h.trans (by
    simpa only [ENNReal.coe_mul, ENNReal.coe_pow, mul_assoc] using
      mul_le_mul_right (hX.randomized_rectangleProjection_le hp a b g hg hgp) (K : ℝ≥0∞))

/-- Rectangular projections may act on the output fibre instead. Only its line Hilbert
bound is needed for the same randomized operator-coefficient estimate. -/
theorem RadBound.randomized_rectangleProjection_le_of_codomain
    {s : Set (X →L[ℂ] Y)} (hA : RadBound p.toReal s K)
    (hY : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (A : ι → X →L[ℂ] Y) (hAs : ∀ i, A i ∈ s)
    (a b : ι → d → ℝ) (g : ι → EuclideanSpace ℝ d → X)
    (hg : ∀ i, Integrable (g i)) (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ A i (rectangleProjectionSymbol X (a i) (b i) ξ (g i ξ))) z.1) p
      (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      (K * C ^ Fintype.card d : ℝ≥0) * eLpNorm
        (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦
          ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
        (volume.prod (Measure.pi fun _ ↦ ν)) := by
  have heq (i : ι) (ξ : EuclideanSpace ℝ d) :
      A i (rectangleProjectionSymbol X (a i) (b i) ξ (g i ξ)) =
        rectangleProjectionSymbol Y (a i) (b i) ξ (A i (g i ξ)) := by
    simp only [rectangleProjectionSymbol_apply]
    split_ifs <;> simp_all
  simp_rw [heq]
  have hi (i : ι) : Integrable (fun ξ ↦ A i (g i ξ)) := (A i).integrable_comp (hg i)
  have hip (i : ι) : MemLp (𝓕⁻ (fun ξ ↦ A i (g i ξ))) p volume := by
    rw [funext ((A i).fourierInv_comp (hg i))]
    exact (A i).comp_memLp' (hgp i)
  have h := hY.randomized_rectangleProjection_le (ν := ν) hp a b
    (fun i ξ ↦ A i (g i ξ)) hi hip
  simp_rw [(A _).fourierInv_comp (hg _)] at h
  have hrad := hA.eLpNorm_sum_apply_prod_le (ν := ν) (σ := volume) A hAs
    (fun i ↦ 𝓕⁻ (g i)) (fun i ↦ (hg i).continuous_fourierInv.aestronglyMeasurable)
  rw [ENNReal.ofReal_toReal hp_top] at hrad
  exact h.trans (by
    simpa only [ENNReal.coe_mul, ENNReal.coe_pow, mul_left_comm, mul_assoc] using
      mul_le_mul_right hrad (C ^ Fintype.card d : ℝ≥0∞))

omit [Fintype d] [CompleteSpace X] [CompleteSpace Y] in
private theorem stronglyMeasurable_operator_rectangle [Countable d]
    {α : Type*} [MeasurableSpace α]
    (a b : α → d → ℝ) (ha : ∀ j, Measurable (fun t ↦ a t j))
    (hb : ∀ j, Measurable (fun t ↦ b t j))
    (A : α → X →L[ℂ] Y) (hA : StronglyMeasurable A) :
    StronglyMeasurable (fun z : α × EuclideanSpace ℝ d ↦
      (A z.1).comp (rectangleProjectionSymbol X (a z.1) (b z.1) z.2)) := by
  have hs : MeasurableSet {z : α × EuclideanSpace ℝ d |
      ∀ j, a z.1 j < z.2 j ∧ z.2 j < b z.1 j} := by
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    have hj : Measurable (fun z : α × EuclideanSpace ℝ d ↦ z.2 j) :=
      ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 (d → ℝ))).comp measurable_snd
    exact (measurableSet_lt ((ha j).comp measurable_fst) hj).inter
      (measurableSet_lt hj ((hb j).comp measurable_fst))
  simp only [rectangleProjectionSymbol_apply, apply_ite,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_zero]
  exact (hA.comp_measurable measurable_fst).ite hs stronglyMeasurable_const

/-- Integrating Rademacher-bounded operator coefficients against independently varying
rectangular projections costs the integral of their common bound times the dimension-th
power of either line Hilbert bound. The coefficient-family estimate is required only
almost everywhere in the parameter; no finiteness of that measure is needed. -/
theorem eLpNorm_sum_fourierInv_integral_operator_rectangleProjection_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (a b : ι → α → d → ℝ) (ha : ∀ i j, Measurable (fun t ↦ a i t j))
    (hb : ∀ i j, Measurable (fun t ↦ b i t j))
    (A : ι → α → X →L[ℂ] Y) (hA : ∀ i, StronglyMeasurable (A i))
    (B : α → ℝ≥0) (hB : Integrable (fun t ↦ (B t : ℝ)) μ)
    (hrad : ∀ᵐ t ∂μ, RadBound p.toReal (range (fun i ↦ A i t)) (B t))
    (g : ι → EuclideanSpace ℝ d → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ (∫ t, (A i t).comp (rectangleProjectionSymbol X (a i t) (b i t) ξ)
        ∂μ) (g i ξ)) z.1) p (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      C ^ Fintype.card d * (∫⁻ t, (B t : ℝ≥0∞) ∂μ) * eLpNorm
        (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦
          ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
        (volume.prod (Measure.pi fun _ ↦ ν)) := by
  classical
  let m (i : ι) (t : α) (ξ : EuclideanSpace ℝ d) :=
    (A i t).comp (rectangleProjectionSymbol X (a i t) (b i t) ξ)
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have hAB : ∀ᵐ t ∂μ, ∀ i, ‖A i t‖ ≤ B t :=
    hrad.mono fun t ht i ↦ ht.norm_le hpos (mem_range_self i)
  have hmB (i : ι) : ∀ᵐ z ∂μ.prod volume, ‖m i z.1 z.2‖ ≤ B z.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hAB] with z hz
    simp only [m, rectangleProjectionSymbol_apply, apply_ite,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_zero]
    split_ifs
    · exact hz i
    · simp
  have hslice : ∀ᵐ t ∂μ,
      eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
        𝓕⁻ (fun ξ ↦ m i t ξ (g i ξ)) z.1) p
        (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      (B t * C ^ Fintype.card d : ℝ≥0) * eLpNorm
        (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦
          ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
        (volume.prod (Measure.pi fun _ ↦ ν)) := hrad.mono fun t ht ↦ by
    rcases hH with hX | hY
    · exact ht.randomized_rectangleProjection_le (ν := ν) hX hp hp_top
        (fun i ↦ A i t) (fun i ↦ mem_range_self i)
        (fun i ↦ a i t) (fun i ↦ b i t) g hg hgp
    · exact ht.randomized_rectangleProjection_le_of_codomain (ν := ν) hY hp hp_top
        (fun i ↦ A i t) (fun i ↦ mem_range_self i)
        (fun i ↦ a i t) (fun i ↦ b i t) g hg hgp
  have hbound := eLpNorm_sum_fourierInv_integral_symbol_apply_le hp m
    (fun i ↦ stronglyMeasurable_operator_rectangle (a i) (b i) (ha i) (hb i) (A i) (hA i))
    (fun _ t ↦ B t) (fun _ ↦ hB) hmB g hg hslice
  have hmeas : AEMeasurable (fun t ↦ (B t : ℝ≥0∞)) μ := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hB.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  refine hbound.trans_eq ?_
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, mul_assoc, lintegral_mul_const'' _ hmeas]
  ac_rfl

end TauCeti
