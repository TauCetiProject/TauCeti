/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.HessianMultiplier.WeakDerivatives
public import TauCeti.Probability.Distributions.Gaussian.Complexification.Space

/-!
# Real weak second derivatives from Hessian multipliers

A Hessian multiplier bound on the Gaussian complexification of a real Banach space
controls real weak second derivatives with the same constant. The isometric real
inclusion commutes with the distributional Laplacian, and the contractive real
projection commutes with weak differentiation. Thus no first weak derivative is
needed and no constant is lost in passing back to the real space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Proposition 5.5.4 and Lemma 5.5.5.
* The same authors, [Erratum to Lemma 5.5.5](https://fa.ewi.tudelft.nl/~neerven/ABS/errata-vol1.pdf).
-/

public noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

open GaussianComplexification

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)]

/-- A Hessian multiplier bound on the Gaussian complexification gives a real weak
second directional derivative with the same bound, for every real `Lᵖ` input with
weak Laplacian in `Lᵖ`. Neither first directional derivative is assumed to exist. -/
theorem FourierMultiplierBound.exists_real_hasWeakIteratedLineDerivOn_of_mem_graph_weakLaplacianLp
    {v w : E} {C : ℝ≥0}
    (h : FourierMultiplierBound p
      (fun ξ ↦ hessianSymbol v w ξ • ContinuousLinearMap.id ℂ (GaussianComplexification p X)) C)
    {f g : Lp X p (volume : Measure E)} (hfg : (f, g) ∈ (weakLaplacianLp E X p).graph) :
    ∃ d : Lp X p (volume : Measure E), ‖d‖ ≤ C * ‖g‖ ∧
      HasWeakIteratedLineDerivOn volume ⊤ (f : E → X) (d : E → X) ![w, v] := by
  let J := (ofRealLI (p := p) (X := X)).toContinuousLinearMap
  let R : GaussianComplexification p X →L[ℝ] X := reCLM
  obtain ⟨d, hd, hderiv⟩ :=
    h.exists_hasWeakIteratedLineDerivOn_of_mem_graph_weakLaplacianLp
      (Fact.out : p ≠ ∞) (J.compLpL_mem_graph_weakLaplacianLp hfg)
  have hg : ‖J.compLpL p volume g‖ = ‖g‖ :=
    J.norm_compLp_of_isometry (ofRealLI (p := p) (X := X)).isometry g
  refine ⟨R.compLpL p volume d, ?_, ?_⟩
  · calc
      ‖R.compLpL p volume d‖ ≤ ‖R‖ * ‖d‖ := R.norm_compLp_le d
      _ ≤ 1 * ‖d‖ := by gcongr; exact norm_reCLM_le
      _ ≤ C * ‖g‖ := by simpa only [one_mul, hg] using hd
  · have hreal := hderiv.clm_comp R
    have hf : (fun x ↦ R (J.compLpL p volume f x)) =ᵐ[volume] (f : E → X) := by
      filter_upwards [J.coeFn_compLpL f] with x hx
      simp [hx, J, R]
    exact (hreal.congr_ae (by simpa using hf)).congr_ae_deriv
      (by simpa using (R.coeFn_compLpL d).symm)

end TauCeti
