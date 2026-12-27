/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.GeneralizedTangent
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Projection
import TauCeti.Geometry.Manifold.VectorBundle.Pullback

/-!
# Orthogonal projections onto the generalized normal directions

Let `u : S → N` be a nonconstant smooth pseudoholomorphic curve from a connected Riemann surface
into a manifold with a smooth almost complex structure `J`, and choose a metric on `TN`.
The orthogonal projections of `T_{u y} N` onto the orthogonal complements of the generalized
tangent spaces `T_u(y)` (`TauCeti.generalizedTangentSpace`) form an endomorphism field along `u` as
regular as the metric, critical points of `u` included
(`TauCeti.contMDiffAt_starProjection_orthogonal_generalizedTangentSpace`). This is the case of a
smooth local frame of `T_u` in `ContMDiffAt.starProjection_orthogonal_of_eventually_span_eq`,
which orthogonalizes the frame by Gram–Schmidt, as for the normal projections of an immersion
(`ContMDiffAt.starProjection_orthogonal_range_mfderiv`). Off the critical points `T_u(y)` is the
range of `du_y`; the frames of `T_u` extend this description across the critical points.
-/

public section

open Bundle Filter
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [PreconnectedSpace S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I y)]
  {n : WithTop ℕ∞} [IsContMDiffRiemannianBundle I n E (fun y : N ↦ TangentSpace I y)]
  {J : SmoothAlmostComplexStructure I N} {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}

/-- The orthogonal projection of `T_{u y} N` onto the orthogonal complement of the generalized
tangent space `T_u(y)` is a `C^n` endomorphism field along `u`, for a `C^n` metric on `TN`. -/
theorem contMDiffAt_starProjection_orthogonal_generalizedTangentSpace
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (hn : n ≤ ∞) (y₀ : S) :
    ContMDiffAt 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) (u y)
        (generalizedTangentSpace I u y : Submodule ℝ (TangentSpace I (u y)))ᗮ.starProjection)
      y₀ := by
  -- A smooth local frame of `T_u` near `y₀` spans `T_u` and is continuous along `u`.
  obtain ⟨U, hU, hy₀, X, hX, hXs⟩ := hasLocalContMDiffSubbundleFrames_iff.1
    (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne) y₀
  refine ((u.contMDiff y₀).of_le hn).starProjection_orthogonal_of_eventually_span_eq
    (v := fun i y ↦ (X i y : TangentSpace I (u y))) (fun i ↦ ?_) (hX.linearIndependent hy₀)
    (eventually_of_mem (hU.mem_nhds hy₀) fun y hy ↦ hX.span_eq hy)
  have h := (hXs i).contMDiffAt (hU.mem_nhds hy₀)
  rw [Bundle.Pullback.contMDiffAt_iff u (u.contMDiff y₀)] at h
  exact h.2.of_le hn

end TauCeti
