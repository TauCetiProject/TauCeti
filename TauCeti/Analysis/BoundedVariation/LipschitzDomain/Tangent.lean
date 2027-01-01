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
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Tangent
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Basic
import TauCeti.Geometry.MeasureTheory.Rectifiable.Subspace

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
  {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] {Ω : Set V}

/-- The boundary of a Lipschitz domain is countably rectifiable in codimension one. -/
theorem countablyRectifiable_frontier [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hΩ : Ω.IsLipschitzDomain E) :
    CountablyRectifiable (finrank ℝ V - 1) (frontier Ω) := by
  refine isClosed_frontier.isLindelof.induction_on (fun _ _ h hs ↦ hs.mono h)
    (fun _ ↦ CountablyRectifiable.sUnion) fun x hx ↦ ?_
  obtain ⟨e, φ, L, a, b, hc, he⟩ := isLipschitzDomain_iff_exists_mem_normalCylinder.1 hΩ x hx
  have hU := ((isOpen_normalCylinder a b).preimage e.continuous).mem_nhds (x := x) he
  refine ⟨_, inter_mem_nhdsWithin _ hU, ?_⟩
  have : FiniteDimensional ℝ E := e.linearIsometryEquiv.finiteDimensional_snd
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  rw [← e.linearIsometryEquiv.finrank_snd, ← hc.image_boundaryParametrization]
  exact (CountablyRectifiable.of_finiteDimensional _).image
    hc.lipschitzWith_boundaryParametrization.lipschitzOnWith

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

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
  filter_upwards [ae_restrict_mem measurableSet_reducedBoundary,
    ae_approximateTangentPlane_reducedBoundary] with x hx hp
  exact ⟨norm_outerNormal hx, (approximateTangentPlane_congr_ae h x).trans hp⟩

end Set.IsLipschitzDomain
