/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.Analysis.Fourier.HessianMultiplier.Real
public import TauCeti.Analysis.Fourier.RieszTransform.Real

/-!
# Weak second derivatives from bounded Riesz multipliers

Two directional Riesz multiplier bounds give a weak second directional derivative for every
`Lᵖ` function whose weak Laplacian lies in `Lᵖ`. The bound is the product of the Riesz bounds,
and no intermediate first derivative is assumed.

For real Banach targets, a real Hilbert transform and its Gaussian-valued Fourier
realization give the estimate with constant `‖H‖² ‖v‖ ‖w‖`. The graph of the weak
Laplacian and the resulting derivative are both on the real space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Proposition 5.5.4 and Lemma 5.5.5.
* The same authors, [Erratum to Lemma 5.5.5](https://fa.ewi.tudelft.nl/~neerven/ABS/errata-vol1.pdf).
-/

public noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- Composing two directional Riesz multipliers and changing sign gives a Hessian
multiplier bound with the product of their constants. -/
theorem FourierMultiplierBound.hessian_of_riesz {v w : E} {C D : ℝ≥0}
    (hv : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol v ξ • ContinuousLinearMap.id ℂ X) C)
    (hw : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol w ξ • ContinuousLinearMap.id ℂ X) D) :
    FourierMultiplierBound p
      (fun ξ ↦ hessianSymbol v w ξ • ContinuousLinearMap.id ℂ X) (C * D) := by
  have h := (hv.comp hw).neg
  have heq : -(fun ξ ↦ (rieszSymbol v ξ • ContinuousLinearMap.id ℂ X).comp
      (rieszSymbol w ξ • ContinuousLinearMap.id ℂ X)) =
      (fun ξ ↦ hessianSymbol v w ξ • ContinuousLinearMap.id ℂ X) := by
    ext ξ x
    simp only [Pi.neg_apply, FunLike.coe_neg, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, smul_smul, rieszSymbol_mul_rieszSymbol,
      neg_smul, neg_neg]
  rwa [heq] at h

/-- Two finite Riesz multiplier bounds control weak second directional derivatives by
the weak Laplacian, with the product of their constants. This applies to arbitrary complex
Banach fibres and requires no first weak derivative as an input. -/
theorem exists_hasWeakIteratedLineDerivOn_of_fourierMultiplierBound_rieszSymbol
    (hp : p ≠ ∞) {v w : E} {C D : ℝ≥0}
    (hv : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol v ξ • ContinuousLinearMap.id ℂ X) C)
    (hw : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol w ξ • ContinuousLinearMap.id ℂ X) D)
    {f g : Lp X p (volume : Measure E)} (hfg : (f, g) ∈ (weakLaplacianLp E X p).graph) :
    ∃ d : Lp X p (volume : Measure E), ‖d‖ ≤ (C * D : ℝ≥0) * ‖g‖ ∧
      HasWeakIteratedLineDerivOn volume ⊤ (f : E → X) (d : E → X) ![w, v] :=
  (hv.hessian_of_riesz hw).exists_hasWeakIteratedLineDerivOn_of_mem_graph_weakLaplacianLp hp hfg

end TauCeti

namespace ContinuousLinearMap

open TauCeti
open TauCeti.GaussianComplexification renaming ofRealLI → gaussianReal
open scoped FourierTransform

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)]

/-- A real Hilbert transform with its Gaussian-valued Fourier realization controls
all real weak second directional derivatives by `‖H‖² ‖v‖ ‖w‖` times the norm of the
weak Laplacian. No first weak derivative, UMD assumption, or normalization of the
directions is required. -/
theorem exists_hasWeakIteratedLineDerivOn_of_hilbert
    (H : Lp X p (volume : Measure ℝ) →L[ℝ] Lp X p (volume : Measure ℝ))
    (T : Lp (GaussianComplexification p X) p (volume : Measure ℝ) →L[ℂ]
      Lp (GaussianComplexification p X) p (volume : Measure ℝ))
    (hT : ∀ (b : ℝ → GaussianComplexification p X) (_hb : Integrable b)
      (hbp : MemLp (𝓕⁻ b) p volume),
      (T (hbp.toLp (𝓕⁻ b)) : ℝ → GaussianComplexification p X) =ᵐ[volume]
        𝓕⁻ (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • b ξ))
    (hH : ∀ f, T ((gaussianReal (p := p)).compLpₗᵢ p volume f) =
      (gaussianReal (p := p)).compLpₗᵢ p volume (H f))
    (v w : E) {f g : Lp X p (volume : Measure E)}
    (hfg : (f, g) ∈ (weakLaplacianLp E X p).graph) :
    ∃ d : Lp X p (volume : Measure E), ‖d‖ ≤ ‖H‖ ^ 2 * ‖v‖ * ‖w‖ * ‖g‖ ∧
      HasWeakIteratedLineDerivOn volume ⊤ (f : E → X) (d : E → X) ![w, v] := by
  have hb := T.fourierMultiplierBound_of_fourier
    ((memLp_rieszSymbol (1 : ℝ) volume).isFourierSymbol_smul_id
      (GaussianComplexification p X)) hT
  have hv := hb.riesz_of_hilbert (Fact.out : 1 ≤ p) v
  have hw := hb.riesz_of_hilbert (Fact.out : 1 ≤ p) w
  obtain ⟨d, hd, hderiv⟩ :=
    (hv.hessian_of_riesz hw).exists_real_hasWeakIteratedLineDerivOn_of_mem_graph_weakLaplacianLp hfg
  refine ⟨d, ?_, hderiv⟩
  have hnorm := T.norm_eq_of_ofRealLI_compLpₗᵢ_comm H hH
  simp only [NNReal.coe_mul, coe_nnNorm, hnorm] at hd
  convert hd using 1
  ring

end ContinuousLinearMap
