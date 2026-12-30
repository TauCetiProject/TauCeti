/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Plane.Basic
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.Perimeter
import TauCeti.Analysis.BoundedVariation.Rectifiable
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Tangent
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Basic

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
  have : IsFiniteMeasureOnCompacts (μHE[finrank ℝ V - 1].restrict (frontier Ω)) := by
    refine ⟨fun K hK ↦ ?_⟩
    rw [Measure.restrict_apply hK.measurableSet, inter_comm]
    exact hΩ.euclideanHausdorffMeasure_frontier_inter_lt_top hK
  rw [ae_restrict_iff' isClosed_frontier.measurableSet]
  have huniq := hΩ.countablyRectifiable_frontier.ae_existsUnique_isApproximateTangentPlane
    isClosed_frontier.measurableSet.nullMeasurableSet
  filter_upwards [h.mem_iff, huniq] with x hx hu hxΩ
  have hxR := hx.mp hxΩ
  refine ⟨norm_outerNormal hxR, ?_⟩
  by_cases hn : 2 ≤ finrank ℝ V
  · have hp := (IsApproximateTangentPlane.congr_ae h).mpr
      (isApproximateTangentPlane_reducedBoundary hn hxR)
    exact hp.approximateTangentPlane_eq fun _ hq ↦ (hu hxΩ).unique hq hp
  · have hν : outerNormal volume ⊤ Ω x ≠ 0 :=
      norm_ne_zero_iff.mp ((norm_outerNormal hxR).trans_ne one_ne_zero)
    rw [show finrank ℝ V - 1 = 0 by omega, approximateTangentPlane_zero, eq_comm,
      ← Submodule.finrank_eq_zero,
      Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hν]
    omega

end Set.IsLipschitzDomain
