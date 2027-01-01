/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Plane.Basic
import TauCeti.Analysis.BoundedVariation.HausdorffMeasure
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.Perimeter
import TauCeti.Analysis.BoundedVariation.Rectifiable
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Tangent

/-!
# Tangent planes of Lipschitz boundaries

On the frontier of a Lipschitz domain the canonical approximate tangent plane is almost
everywhere the hyperplane perpendicular to the measure-theoretic outer normal. This identifies
the plane used for tangential differentiation and restriction of forms with the one determined
by the normal in the Gauss–Green formula.
-/

public section

open MeasureTheory Module Set TauCeti
open scoped InnerProductSpace

namespace Set.IsLipschitzDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Set V}

/-- The boundary of a Lipschitz domain is countably rectifiable in codimension one. -/
theorem countablyRectifiable_frontier (hΩ : Ω.IsLipschitzDomain E) :
    CountablyRectifiable (finrank ℝ V - 1) (frontier Ω) := by
  have h := hΩ.frontier_inter_ae_eq_reducedBoundary (μ := volume) ⊤
  simpa using countablyRectifiable_reducedBoundary.congr h.symm

/-- At almost every boundary point the outer normal is a unit vector and its orthogonal
complement is the canonical approximate tangent plane. This includes endpoints of intervals,
where the plane is zero. -/
theorem ae_norm_outerNormal_eq_one_and_approximateTangentPlane_eq (hΩ : Ω.IsLipschitzDomain E) :
    ∀ᵐ x ∂μHE[finrank ℝ V - 1].restrict (frontier Ω),
      ‖outerNormal volume ⊤ Ω x‖ = 1 ∧
      approximateTangentPlane (finrank ℝ V - 1) (frontier Ω) x =
        (ℝ ∙ outerNormal volume ⊤ Ω x)ᗮ := by
  have h : frontier Ω =ᵐ[μHE[finrank ℝ V - 1]] reducedBoundary volume ⊤ Ω := by
    simpa using hΩ.frontier_inter_ae_eq_reducedBoundary (μ := volume) ⊤
  rw [Measure.restrict_congr_set h]
  have : IsFiniteMeasureOnCompacts
      (μHE[finrank ℝ V - 1].restrict (reducedBoundary volume ⊤ Ω)) := by
    refine ⟨fun K hK ↦ ?_⟩
    rw [Measure.restrict_apply hK.measurableSet, inter_comm]
    exact euclideanHausdorffMeasure_reducedBoundary_inter_lt_top hK (subset_univ K)
  filter_upwards [ae_restrict_mem measurableSet_reducedBoundary,
    ae_approximateTangentPlane_reducedBoundary] with x hx hp
  exact ⟨norm_outerNormal hx, (approximateTangentPlane_congr_ae h x).trans hp⟩

end Set.IsLipschitzDomain
