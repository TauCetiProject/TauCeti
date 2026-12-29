/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Density.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CharDensity

/-!
# Smooth density line bundles

The density line of a finite-dimensional real smooth vector bundle is smooth: its
transition functions are absolute determinants of invertible vector transitions.
For tangent bundles this gives the real density bundle `TauCeti.DensityBundle` of a manifold,
without a choice of orientation or metric.

The bundle, its smoothness, its charts and the criterion for smoothness of sections
(`TauCeti.CharDensity.contMDiffAt_section_iff`) are those of the twisted densities of
`TauCeti.Geometry.Manifold.VectorBundle.CharDensity`, for the character `|·|` of the determinant.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 16, Densities.
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- The real density line of a manifold: the fibre at `x` is the space of top-dimensional
signed densities on its actual tangent space. -/
abbrev DensityBundle (M : Type*) [TopologicalSpace M] [ChartedSpace H M] (x : M) :=
  Density (TangentSpace I x) (Module.finrank ℝ E)

variable {I} in
/-- The base set of the preferred trivialization of the density line of `M` at `x` is the source
of the chart of `M` at `x`. -/
@[simp]
theorem DensityBundle.baseSet_trivializationAt [IsManifold I 1 M] (x : M) :
    (trivializationAt ℝ (DensityBundle I M) x).baseSet = (chartAt H x).source :=
  CharDensity.baseSet_trivializationAt absHom x

variable {I} in
/-- **Change of preferred frame of the density line.** On the overlap of the charts at `α'` and at
`α`, the change of the preferred frames of the density line of `M` from `α'` to `α` is
multiplication by the absolute determinant of the tangent coordinate change from the chart at `α`
to the chart at `α'`. -/
theorem DensityBundle.coordChangeL_trivializationAt [IsManifold I 1 M] {α α' x : M}
    (hx : x ∈ (chartAt H α').source ∩ (chartAt H α).source) :
    ((trivializationAt ℝ (DensityBundle I M) α').coordChangeL ℝ
        (trivializationAt ℝ (DensityBundle I M) α) x : ℝ →L[ℝ] ℝ) =
      |(tangentCoordChange I α α' x).det| • ContinuousLinearMap.id ℝ ℝ :=
  CharDensity.coordChangeL_trivializationAt absHom hx

end TauCeti
