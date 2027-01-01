/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.LipschitzDomain.Perimeter
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Tangent

/-!
# Approximate tangents to Lipschitz boundaries

Surface measure on the frontier of a Lipschitz domain has the hyperplane perpendicular to
the measure-theoretic outer normal as its approximate tangent almost everywhere. This identifies
the planes used for tangential restriction of differential forms without selecting local charts.
-/

public section

open MeasureTheory Module TauCeti TopologicalSpace

namespace Set.IsLipschitzDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Set V}

/-- The approximate tangent of surface measure is the orthogonal complement of the outer
normal, with multiplicity one, at almost every frontier point in the open set `U`. -/
theorem ae_hasApproxTangentSpace_frontier (hΩ : Ω.IsLipschitzDomain E) (U : Opens V) :
    ∀ᵐ x ∂(μHE[finrank ℝ V - 1] : Measure V).restrict (frontier Ω ∩ U),
      ((μHE[finrank ℝ V - 1] : Measure V).restrict (frontier Ω ∩ U)).HasApproxTangentSpace x
        (ℝ ∙ outerNormal volume U Ω x)ᗮ 1 := by
  rw [Measure.restrict_congr_set (hΩ.frontier_inter_ae_eq_reducedBoundary (μ := volume) U)]
  refine ae_restrict_of_forall_mem measurableSet_reducedBoundary fun x hx ↦ ?_
  have h := hasApproxTangentSpace_map_variationMeasure hx
  have heq : (variationMeasure volume U (Ω.indicator 1)).map ((↑) : U → V) =
      μHE[finrank ℝ V - 1].restrict (reducedBoundary volume U Ω) := by
    ext A hA
    rw [Measure.map_apply measurable_subtypeVal hA, restrict_reducedBoundary_apply hA]
  rwa [heq] at h

end Set.IsLipschitzDomain
