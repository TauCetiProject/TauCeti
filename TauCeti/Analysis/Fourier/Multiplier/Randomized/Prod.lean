/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Prod
import TauCeti.Analysis.InnerProductSpace.LinearIsometry

/-!
# Dimension-free lifting of randomized Fourier estimates

A finite randomized family of Fourier multipliers acting on a common input retains its
bound when unused Euclidean frequency variables are adjoined. Orthogonal changes of
variables then lift a line estimate to any unit direction, with the same constant.
The random coefficients may live on any s-finite measure space; in particular this
applies to real signs and unit-circle phases.

These results let one-dimensional randomized convolution estimates act in a chosen
coordinate of a higher-dimensional input. This is the dimension-reduction step used
when a Haar cutoff is removed on the dilates of one Whitney cube. The estimates use the
full inverse Fourier core, arbitrary complex Banach fibres and every exponent,
including infinity. The isometry and product transfers are developed in
`TauCeti.Analysis.Fourier.Multiplier.LinearChangeOfVariables` and
`TauCeti.Analysis.Fourier.Multiplier.Prod`. No operator-norm measurability of the
symbols is required.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 5.5.10.
-/

public noncomputable section

open MeasureTheory WithLp
open scoped ENNReal FourierTransform RealInnerProductSpace

namespace TauCeti

variable {E X Y Ω ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν] [Fintype ι]
  {p C : ℝ≥0∞} {r : ι → Ω → ℂ}

/-- A randomized line-multiplier estimate acts in every unit direction with exactly the
same constant. In particular it acts in a chosen Euclidean coordinate, independently
of the other coordinates. -/
theorem eLpNorm_randomized_fourierInv_comp_inner_le
    {m : ι → ℝ → X →L[ℂ] Y} (hm : ∀ i, IsFourierSymbol volume (m i))
    (hr : ∀ i, AEStronglyMeasurable (r i) ν)
    (h : ∀ (a : ℝ → X), Integrable a → MemLp (𝓕⁻ a) p volume →
      eLpNorm (fun z : ℝ × Ω ↦ ∑ i, r i z.2 •
        𝓕⁻ (fun ξ ↦ m i ξ (a ξ)) z.1) p (volume.prod ν) ≤
          C * eLpNorm (𝓕⁻ a) p volume)
    {v : E} (hv : ‖v‖ = 1) {a : E → X} (ha : Integrable a)
    (hap : MemLp (𝓕⁻ a) p volume) :
    eLpNorm (fun z : E × Ω ↦ ∑ i, r i z.2 •
      𝓕⁻ (fun ξ ↦ m i ⟪ξ, v⟫ (a ξ)) z.1) p (volume.prod ν) ≤
        C * eLpNorm (𝓕⁻ a) p volume := by
  have hb := eLpNorm_randomized_fourierInv_comp_linearIsometryEquiv_le
    (m := fun i (ξ : WithLp 2 (ℝ × (ℝ ∙ v)ᗮ)) ↦ m i ξ.fst)
    (r := r) (ν := ν) (p := p) (C := C)
    (fun b ↦ eLpNorm_randomized_fourierInv_prod_fst_le (a := b) hm hr h)
    (lineOrthogonalIsometry v hv).symm ha hap
  simpa only [lineOrthogonalIsometry_symm_fst, real_inner_comm v] using hb

end TauCeti
