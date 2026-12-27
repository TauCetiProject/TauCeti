/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.ContMDiff.Parametrization

/-!
# Coordinate discs on a Riemann surface

Around each point `b` of a Riemann surface `S`, and inside any neighbourhood of `b`, there is an
open embedding `φ : ℂ → S` with `φ 0 = b` that is pseudoholomorphic at `0` with injective
derivative there (`TauCeti.exists_isOpenEmbedding_isPseudoholomorphicAt_zero`).

The proof takes for `φ` the coordinate ball of `TauCeti.exists_isOpenEmbedding_isLocalDiffeomorph`,
the inverse of a chart after the radial diffeomorphism `OpenPartialHomeomorph.univBall` of `ℂ` onto
a small ball. The radial map is not holomorphic away from the origin, so this `φ` is complex linear
to first order only at `0`. The statement records neither this construction nor the smoothness of
`φ`; use `TauCeti.exists_isOpenEmbedding_isLocalDiffeomorph` where these are needed.

Such a map lets a statement about the local orientation of `S` at `b` be read on all of `ℂ`, for
instance when a frame of a bundle over `S` is chosen along it.
-/

public section

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace TauCeti

open SmoothAlmostComplexStructure

/-- **A coordinate disc on a Riemann surface.** Around each point `b`, inside a given
neighbourhood of `b`, there is an open embedding `φ : ℂ → S` with `φ 0 = b`, pseudoholomorphic at
`0` with injective derivative there. Nothing is asserted about complex linearity away from `0`. -/
theorem exists_isOpenEmbedding_isPseudoholomorphicAt_zero {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] (b : S) {U : Set S}
    (hU : U ∈ 𝓝 b) :
    ∃ φ : C(ℂ, S), IsOpenEmbedding φ ∧ φ 0 = b ∧ range φ ⊆ U ∧
      IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) (ofComplexManifold ℂ S) φ 0 ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0) := by
  -- A coordinate disc: the inverse chart after a radial map of `ℂ` onto a small ball.
  obtain ⟨φ, hφ0, hφ, hφd, hφU, r, hr, rfl⟩ :=
    exists_isOpenEmbedding_isLocalDiffeomorph (F := ℂ) (n := ⊤) b hU
  set χ := chartAt ℂ b
  set z := OpenPartialHomeomorph.univBall (χ b) r 0
  -- The radial map has derivative `r • id` at `0`, so it is complex linear to first order there.
  have hd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OpenPartialHomeomorph.univBall (χ b) r) 0
      (r • ContinuousLinearMap.id ℝ ℂ) := by
    rw [← OpenPartialHomeomorph.fderiv_univBall_zero hr (χ b)]
    exact ((OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable one_ne_zero
      0).hasFDerivAt.hasMFDerivAt
  have hu : IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) (ofComplexManifold ℂ ℂ)
      (OpenPartialHomeomorph.univBall (χ b) r) 0 :=
    isPseudoholomorphicAt_of_hasMFDerivAt hd fun w ↦
      (congrArg (r • ·) (ofComplexManifold_apply (E := ℂ) (0 : ℂ) w)).trans
        ((smul_comm r Complex.I (show ℂ from w)).trans
          (ofComplexManifold_apply (E := ℂ) z (r • w)).symm)
  have hχ := isPseudoholomorphicAt_chartAt_symm (E := ℂ) (M := S) (x₀ := b) (z := z)
    (by simpa only [z, OpenPartialHomeomorph.univBall_apply_zero] using
      χ.map_source (mem_chart_source ℂ b))
  rw [← ofComplexManifold_self_eq_constSmooth] at hχ
  exact ⟨⟨_, hφ.continuous⟩, hφ, hφ0, hφU, hχ.comp hu,
    ((hφd 0).isInvertible_mfderiv (by simp)).injective⟩

end TauCeti
