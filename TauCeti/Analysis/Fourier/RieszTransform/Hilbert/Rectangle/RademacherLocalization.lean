/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Rectangle.Randomized
public import TauCeti.Analysis.Fourier.Multiplier.Indicator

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

The rectangular estimates adapt the interval estimates
`RadBound.randomized_intervalProjection_le`,
`RadBound.randomized_intervalProjection_le_of_codomain` in
`TauCeti.Analysis.Fourier.RieszTransform.Hilbert.RademacherLocalization`, and
`eLpNorm_sum_fourierInv_integral_intervalProjection_le_of_bound` in
`TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Averaging`, including its joint-measurability
argument. The shared coefficient and averaging arguments are now provided by
`TauCeti.Analysis.Fourier.Multiplier.Indicator`; the unweighted rectangular bound is
`FourierMultiplierBound.randomized_rectangleProjection_le`.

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
  classical
  have heq (i : ι) (ξ : EuclideanSpace ℝ d) :
      rectangleProjectionSymbol X (a i) (b i) ξ (g i ξ) =
        {η : EuclideanSpace ℝ d | ∀ j, a i j < η j ∧ η j < b i j}.indicator (g i) ξ := by
    by_cases hξ : ∀ j, a i j < ξ j ∧ ξ j < b i j <;> simp [hξ]
  simpa only [heq] using
    hA.randomized_indicator_le (ν := ν) hp_top A hAs
      (fun i ↦ {ξ : EuclideanSpace ℝ d | ∀ j, a i j < ξ j ∧ ξ j < b i j}) g (fun i ↦ by
        simpa only [heq] using
          (isFourierSymbol_rectangleProjectionSymbol (X := X) (a i) (b i)).integrable_apply
            (hg i)) (by
        simpa only [heq, ENNReal.coe_pow] using
          hX.randomized_rectangleProjection_le (ν := ν) hp a b g hg hgp)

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
  classical
  have heq (i : ι) (ξ : EuclideanSpace ℝ d) :
      rectangleProjectionSymbol X (a i) (b i) ξ (g i ξ) =
        {η : EuclideanSpace ℝ d | ∀ j, a i j < η j ∧ η j < b i j}.indicator (g i) ξ := by
    by_cases hξ : ∀ j, a i j < ξ j ∧ ξ j < b i j <;> simp [hξ]
  have heqY (f : EuclideanSpace ℝ d → Y) (i : ι) (ξ : EuclideanSpace ℝ d) :
      rectangleProjectionSymbol Y (a i) (b i) ξ (f ξ) =
        {η : EuclideanSpace ℝ d | ∀ j, a i j < η j ∧ η j < b i j}.indicator f ξ := by
    by_cases hξ : ∀ j, a i j < ξ j ∧ ξ j < b i j <;> simp [hξ]
  simpa only [heq] using
    hA.randomized_indicator_le_of_codomain (ν := ν) hp_top A hAs
      (fun i ↦ {ξ : EuclideanSpace ℝ d | ∀ j, a i j < ξ j ∧ ξ j < b i j}) g hg hgp
      (fun f hf hfp ↦ by
        simpa only [heqY, ENNReal.coe_pow] using
          hY.randomized_rectangleProjection_le (ν := ν) hp a b f hf hfp)

omit [Fintype d] [CompleteSpace X] in
private theorem measurableSet_parameter_rectangle [Countable d]
    {α : Type*} [MeasurableSpace α]
    (a b : α → d → ℝ) (ha : ∀ j, Measurable (fun t ↦ a t j))
    (hb : ∀ j, Measurable (fun t ↦ b t j)) :
    MeasurableSet {z : α × EuclideanSpace ℝ d |
      ∀ j, a z.1 j < z.2 j ∧ z.2 j < b z.1 j} := by
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  have hj : Measurable (fun z : α × EuclideanSpace ℝ d ↦ z.2 j) :=
    ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 (d → ℝ))).comp measurable_snd
  exact (measurableSet_lt ((ha j).comp measurable_fst) hj).inter
    (measurableSet_lt hj ((hb j).comp measurable_fst))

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
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have hAB : ∀ᵐ t ∂μ, ∀ i, ‖A i t‖ ≤ B t :=
    hrad.mono fun t ht i ↦ ht.norm_le hpos (mem_range_self i)
  have hslice : ∀ᵐ t ∂μ,
      eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
        𝓕⁻ (fun ξ ↦ A i t (rectangleProjectionSymbol X (a i t) (b i t) ξ (g i ξ))) z.1) p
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
  have hbound := eLpNorm_sum_fourierInv_integral_indicator_le_of_bound hp
    (fun i t ↦ {ξ : EuclideanSpace ℝ d | ∀ j, a i t j < ξ j ∧ ξ j < b i t j})
    (fun i ↦ measurableSet_parameter_rectangle (a i) (b i) (ha i) (hb i))
    A hA B hB hAB g hg
    (by simpa [rectangleProjectionSymbol_apply, indicator, apply_ite, ite_apply,
      ENNReal.coe_mul, ENNReal.coe_pow, mul_assoc] using hslice)
  simpa [rectangleProjectionSymbol_apply, indicator, apply_ite, ite_apply,
    mul_left_comm, mul_assoc] using hbound

end TauCeti
