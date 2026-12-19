/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.WeakStar
public import Mathlib.Analysis.Convolution
import Mathlib.Topology.ContinuousMap.CocompactMap

/-!
# Convolution limits for bounded families of integrable kernels

Eventually integrable, uniformly `L¹`-bounded scalar kernels have a limiting finite scalar measure
along a common nontrivial refinement of the parameter filter. Convolving with any continuous
function vanishing at infinity then converges pointwise to convolution with that measure. Both the
test function and the spatial point may vary after the filter and measure have been chosen.

This applies in particular to the kernels obtained by applying a bounded translation-invariant
`L¹` operator to a contractive approximate identity. No invariance or regularity of the
reference measure is needed for the compactness assertion itself.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public noncomputable section

open Filter MeasureTheory
open scoped Topology ZeroAtInfty Convolution

namespace TauCeti

variable {G 𝕜 ι : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [RCLike 𝕜]

/-- A bounded family of eventually integrable kernels has a common limiting scalar measure for all
convolutions with `C₀` functions, at every spatial point, retaining its `L¹` bound as a bound
on total variation. The refinement and the measure are independent of the test function
and the spatial point. -/
theorem exists_tendsto_convolution_of_integral_norm_le
    {ρ : Measure G} (k : ι → G → 𝕜) (l : Filter ι) [NeBot l]
    (hk : ∀ᶠ i in l, Integrable (k i) ρ) {C : ℝ}
    (hC : ∀ᶠ i in l, ∫ y, ‖k i y‖ ∂ρ ≤ C) :
    ∃ (ν : VectorMeasure G 𝕜) (l' : Filter ι),
      ν.variation.Regular ∧ ν.variation.real Set.univ ≤ C ∧ l' ≤ l ∧ NeBot l' ∧
      ∀ (f : C₀(G, 𝕜)) (x : G),
        Tendsto (fun i ↦ (k i ⋆[ContinuousLinearMap.mul ℝ 𝕜, ρ] (f : G → 𝕜)) x)
          l' (𝓝 (∫ᵛ y, f (x - y) ∂[ContinuousLinearMap.mul ℝ 𝕜; ν])) := by
  obtain ⟨ν, l', hν, hnorm, hle, hne, hlim⟩ :=
    VectorMeasure.exists_tendsto_integral_mul_of_integral_norm_le k l hk hC
  refine ⟨ν, l', hν, hnorm, hle, hne, fun f x ↦ ?_⟩
  simpa only [ZeroAtInftyContinuousMap.coe_comp_to_continuous_fun,
    Homeomorph.toCocompactMap_toFun, Homeomorph.coe_subLeft, Function.comp_apply,
    convolution_def, ContinuousLinearMap.mul_apply', mul_comm] using
    hlim (f.comp (Homeomorph.subLeft x).toCocompactMap)

end TauCeti
