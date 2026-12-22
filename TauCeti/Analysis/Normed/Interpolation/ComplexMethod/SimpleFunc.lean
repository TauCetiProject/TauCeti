/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Density
import TauCeti.MeasureTheory.Function.Lp.DenseSpan

/-!
# Simple intersection-valued functions in Bochner interpolation spaces

For a complex Banach couple `(X₀, X₁)`, finite-measure simple functions with values in
`X₀ ∩ X₁` are dense in `Lᵖ(μ; [X₀, X₁]_θ)` when `1 ≤ p < ∞`. This gives a common core on which
pointwise constructions from the endpoint intersection determine bounded operators on the
Bochner space of interpolated fibres. The measure is arbitrary, and no separability of the
endpoints is required.

The theorem combines `ComplexMethodSpace.denseRange_ofInter` with
`ContinuousLinearMap.dense_compLp_simpleFunc`: postcomposing finite-measure simple functions by a
continuous linear map with dense range gives a dense subset of the target Bochner `Lᵖ` space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.2 (complex interpolation of Bochner spaces).
-/

public noncomputable section

open Function MeasureTheory Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple.ComplexMethodSpace

variable {α X₀ X₁ V : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple ℂ X₀ X₁ V} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Finite-measure simple functions with values in the endpoint intersection, included
pointwise into the complex interpolation space, are dense in its Bochner `Lᵖ` space for
`1 ≤ p < ∞`. -/
theorem dense_simpleFunc_ofInter (θ : ℝ) (hp : p ≠ ∞) :
    Dense {f : Lp (C.ComplexMethodSpace θ) p μ |
      ∃ (u : SimpleFunc α C.inter) (hu : MemLp u p μ),
        μ (support u) < ∞ ∧ (ofInter θ).compLp (hu.toLp u) = f} :=
  (ofInter (C := C) θ).dense_compLp_simpleFunc (denseRange_ofInter θ) hp

end TauCeti.CompatibleCouple.ComplexMethodSpace
