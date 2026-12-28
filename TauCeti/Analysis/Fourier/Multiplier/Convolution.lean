/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Measure
public import TauCeti.MeasureTheory.Function.Lp.Convolution.ComplexMeasure
import TauCeti.Analysis.Fourier.Multiplier.Extension

/-!
# Realizing Fourier–Stieltjes multipliers by convolution

Convolution by a finite complex measure realizes its Fourier–Stieltjes multiplier on every
Bochner Lᵖ space with `1 ≤ p < ∞`. Density of the inverse Fourier core identifies every bounded
realization with this convolution operator. Thus the pointwise integral formula holds for all
Lᵖ inputs, and at exponent one the operator norm is exactly total variation on every nonzero
complex Banach fibre.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform

namespace MeasureTheory.ComplexMeasure

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Convolution by a finite complex measure realizes its Fourier–Stieltjes multiplier on
all integrable frequency data whose inverse transforms belong to Lᵖ. -/
theorem convolutionLp_fourierInv (η : ComplexMeasure V) (hp : p ≠ ∞) {a : V → X}
    (ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume) :
    (η.convolutionLp volume hp (hap.toLp (𝓕⁻ a)) : V → X) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ η.fourier ξ • a ξ) := by
  exact (η.coeFn_convolutionLp_toLp hp hap).trans
    (Filter.Eventually.of_forall fun x ↦ η.integral_fourierInv_eq ha x)

/-- Every bounded realization of a Fourier–Stieltjes multiplier is the convolution operator
on all of Bochner Lᵖ, not only on its inverse Fourier core. -/
theorem eq_convolutionLp_of_fourier (η : ComplexMeasure V) (hp : p ≠ ∞)
    (T : Lp X p (volume : Measure V) →L[ℂ] Lp X p (volume : Measure V))
    (hT : ∀ (a : V → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      (T (hap.toLp (𝓕⁻ a)) : V → X) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ η.fourier ξ • a ξ)) :
    T = η.convolutionLp volume hp := by
  apply ContinuousLinearMap.ext
  intro f
  refine (TauCeti.fourierInvLpDomain.denseRange_toLp hp).induction_on f
    (isClosed_eq T.continuous (η.convolutionLp volume hp).continuous) ?_
  intro a
  rw [TauCeti.fourierInvLpDomain.toLp_def]
  have ha := TauCeti.fourierInvLpDomain.integrable a
  have hap := TauCeti.fourierInvLpDomain.memLp a
  exact Lp.ext ((hT a ha hap).trans (η.convolutionLp_fourierInv hp ha hap).symm)

/-- Convolution by a finite complex measure has L¹ operator norm equal to total variation
on every nonzero complex Banach fibre. -/
theorem norm_convolutionLp_one [Nontrivial X] (η : ComplexMeasure V) :
    ‖η.convolutionLp (F := X) volume ENNReal.one_ne_top‖ = η.variation.real Set.univ := by
  apply le_antisymm (η.norm_convolutionLp_le ENNReal.one_ne_top)
  let T := η.convolutionLp (F := X) volume ENNReal.one_ne_top
  have h : TauCeti.FourierMultiplierBound 1
      (fun ξ ↦ η.fourier ξ • ContinuousLinearMap.id ℂ X) ‖T‖₊ := by
    apply TauCeti.FourierMultiplierBound.of_eLpNorm_le one_ne_zero
      (η.fourierMultiplierBound_fourier (X := X) le_rfl).isFourierSymbol
    intro a ha hap
    have heq := η.convolutionLp_fourierInv ENNReal.one_ne_top ha hap
    have hb := T.le_opENorm (hap.toLp (𝓕⁻ a))
    have hTnorm : ‖T‖ₑ = (‖T‖₊ : ℝ≥0∞) := eNorm_eq_nnNorm T
    rw [hTnorm] at hb
    simpa only [T, Lp.eNorm_def, eLpNorm_congr_ae heq,
      eLpNorm_congr_ae hap.coeFn_toLp,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply] using hb
  have hb := η.variation_le_of_fourierMultiplierBound_one h.scalar_of_bochner
  exact ENNReal.toReal_mono ENNReal.coe_ne_top hb

end MeasureTheory.ComplexMeasure
