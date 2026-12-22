/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.Analysis.Fourier.HessianMultiplier.WeakDerivatives

/-!
# Weak second derivatives from bounded Riesz multipliers

Two directional Riesz multiplier bounds give a weak second directional derivative for every
`Lᵖ` function whose weak Laplacian lies in `Lᵖ`. The bound is the product of the Riesz bounds,
and no intermediate first derivative is assumed.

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
      HasWeakIteratedLineDerivOn volume ⊤ (f : E → X) (d : E → X) ![w, v] := by
  have h := (hv.comp hw).neg
  have heq : -(fun ξ ↦ (rieszSymbol v ξ • ContinuousLinearMap.id ℂ X).comp
      (rieszSymbol w ξ • ContinuousLinearMap.id ℂ X)) =
      (fun ξ ↦ hessianSymbol v w ξ • ContinuousLinearMap.id ℂ X) := by
    ext ξ x
    simp only [Pi.neg_apply, FunLike.coe_neg, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, smul_smul, rieszSymbol_mul_rieszSymbol,
      neg_smul, neg_neg]
  rw [heq] at h
  exact h.exists_hasWeakIteratedLineDerivOn_of_mem_graph_weakLaplacianLp hp hfg

end TauCeti
