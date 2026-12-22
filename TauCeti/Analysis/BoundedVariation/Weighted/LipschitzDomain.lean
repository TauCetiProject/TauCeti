/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.Perimeter
import TauCeti.Analysis.BoundedVariation.Weighted.ReducedBoundary
import TauCeti.Analysis.Sobolev.LipschitzDomain.EssentialBoundary
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The weighted perimeter of a Lipschitz domain

For a `C¹` weight `W` with measure `μ = e^{−W} · volume`, in dimension `n ≥ 2`, a Lipschitz domain
`Ω`, bounded or not, has weighted perimeter

`P_μ(Ω; U) = ∫_{∂Ω ∩ U} e^{−W} dHⁿ⁻¹`

in every open set `U`, with `∂Ω` the topological frontier
(`Set.IsLipschitzDomain.weightedPerimeter_eq_setLIntegral_frontier_inter`), and
`P_μ(Ω) = ∫_{∂Ω} e^{−W} dHⁿ⁻¹` in the whole space
(`Set.IsLipschitzDomain.weightedPerimeter_top_eq_setLIntegral_frontier`). For the Gaussian weight
this computes the Gaussian perimeter `P_γ(Ω)`
(`Set.IsLipschitzDomain.gaussianPerimeter_eq_setLIntegral_frontier`). When `Ω` is bounded the
weighted perimeter is finite (`Set.IsLipschitzDomain.weightedPerimeter_lt_top`).

So for Lipschitz domains the general upper bound of the weighted perimeter by the weighted
Hausdorff measure of the frontier is an equality. The weight `W = 0` is the Euclidean formula
`Set.IsLipschitzDomain.perimeter_eq_euclideanHausdorffMeasure_frontier_inter`. The corresponding
formula for convex sets is `Convex.weightedPerimeter_eq_setLIntegral_frontier_inter`.

A Lipschitz domain has locally finite Euclidean perimeter, so its weighted perimeter is the
weighted Hausdorff measure of its essential boundary, and the essential boundary of a Lipschitz
domain is its frontier.

## References

* E. Milman, J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*, Ann. of Math.
  (2022).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Set Module TauCeti
open scoped ENNReal

namespace Set.IsLipschitzDomain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {W : F → ℝ} {Ω : Set F}

/-- **The weighted perimeter of a Lipschitz domain in an open set.** For a `C¹` weight `W`, in
dimension `n ≥ 2`, a Lipschitz domain `Ω`, bounded or not, has
`P_μ(Ω; U) = ∫_{∂Ω ∩ U} e^{−W} dHⁿ⁻¹` in every open set `U`. Both sides may be infinite. -/
theorem weightedPerimeter_eq_setLIntegral_frontier_inter (hW : ContDiff ℝ 1 W)
    (hn : 2 ≤ finrank ℝ F) (hΩ : Ω.IsLipschitzDomain E) (U : Opens F) :
    weightedPerimeter W U Ω =
      ∫⁻ x in frontier Ω ∩ U, ENNReal.ofReal (Real.exp (-W x)) ∂μHE[finrank ℝ F - 1] := by
  rw [weightedPerimeter_eq_lintegral_essentialBoundary_inter hW hn
      (locallyIntegrableOn_indicator_const hΩ.isOpen.measurableSet.nullMeasurableSet 1)
      fun _ hK _ ↦ hΩ.exists_opens_totalVariationOn_indicator_ne_top hK,
    hΩ.essentialBoundary_eq_frontier]

/-- **The weighted perimeter of a Lipschitz domain.** For a `C¹` weight `W`, in dimension `n ≥ 2`,
a Lipschitz domain `Ω`, bounded or not, has `P_μ(Ω) = ∫_{∂Ω} e^{−W} dHⁿ⁻¹`. -/
theorem weightedPerimeter_top_eq_setLIntegral_frontier (hW : ContDiff ℝ 1 W)
    (hn : 2 ≤ finrank ℝ F) (hΩ : Ω.IsLipschitzDomain E) :
    weightedPerimeter W ⊤ Ω =
      ∫⁻ x in frontier Ω, ENNReal.ofReal (Real.exp (-W x)) ∂μHE[finrank ℝ F - 1] := by
  simpa using hΩ.weightedPerimeter_eq_setLIntegral_frontier_inter hW hn ⊤

/-- **The Gaussian perimeter of a Lipschitz domain.** In dimension `n ≥ 2`, a Lipschitz domain
`Ω`, bounded or not, has `P_γ(Ω) = ∫_{∂Ω} e^{−W} dHⁿ⁻¹` for the Gaussian weight `W`. -/
theorem gaussianPerimeter_eq_setLIntegral_frontier (hn : 2 ≤ finrank ℝ F)
    (hΩ : Ω.IsLipschitzDomain E) :
    gaussianPerimeter Ω =
      ∫⁻ x in frontier Ω, ENNReal.ofReal (Real.exp (-gaussianWeight F x))
        ∂μHE[finrank ℝ F - 1] := by
  rw [gaussianPerimeter_def, hΩ.weightedPerimeter_top_eq_setLIntegral_frontier
    contDiff_gaussianWeight hn]

/-- **A bounded Lipschitz domain has finite weighted perimeter** for every `C¹` weight, in
dimension `n ≥ 2`: its frontier is compact and has finite `Hⁿ⁻¹`-measure. For an unbounded
Lipschitz domain this can fail, as for a half-space with the weight `0`. -/
theorem weightedPerimeter_lt_top (hW : ContDiff ℝ 1 W) (hn : 2 ≤ finrank ℝ F)
    (hΩ : Ω.IsLipschitzDomain E) (hb : Bornology.IsBounded Ω) :
    weightedPerimeter W ⊤ Ω < ∞ := by
  have hfr : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨M, hM⟩ := (hfr.image hW.continuous.neg.rexp).bddAbove
  rw [hΩ.weightedPerimeter_top_eq_setLIntegral_frontier hW hn]
  refine setLIntegral_lt_top_of_le_nnreal (hΩ.euclideanHausdorffMeasure_frontier_lt_top hb).ne
    ⟨M.toNNReal, fun x hx ↦ ?_⟩
  exact ENNReal.ofReal_le_ofReal (hM (mem_image_of_mem _ hx))

end Set.IsLipschitzDomain
