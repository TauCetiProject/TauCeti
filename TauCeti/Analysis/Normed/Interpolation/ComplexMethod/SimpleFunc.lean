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

The theorem uses `ComplexMethodSpace.denseRange_ofInter`, density of simple functions in
Bochner `Lᵖ`, and preservation of dense range by postcomposition on `Lᵖ`.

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
        μ (support u) < ∞ ∧ (ofInter θ).compLp (hu.toLp u) = f} := by
  have hd := ((ofInter (C := C) θ).denseRange_compLpL (denseRange_ofInter θ) hp).comp
    (Lp.simpleFunc.denseRange (E := C.inter) (μ := μ) hp)
    ((ofInter (C := C) θ).compLpL p μ).continuous
  refine hd.mono ?_
  rintro _ ⟨g, rfl⟩
  let u := Lp.simpleFunc.toSimpleFunc g
  have hu : MemLp u p μ := Lp.simpleFunc.memLp g
  refine ⟨u, hu, u.measure_support_lt_top_of_memLp hu
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp, ?_⟩
  simp only [Function.comp_apply, ContinuousLinearMap.compLpL_apply]
  congr 1
  exact congrArg Subtype.val (Lp.simpleFunc.toLp_toSimpleFunc g)

end TauCeti.CompatibleCouple.ComplexMethodSpace
