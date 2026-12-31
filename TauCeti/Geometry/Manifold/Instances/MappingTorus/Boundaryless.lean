/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.Geometry.Manifold.Instances.MappingTorus

/-!
# Mapping tori of boundaryless manifolds are boundaryless

The quotient map `(t, x) ↦ [t, x]` from `ℝ × M` onto the smooth mapping torus of a diffeomorphism
`φ` of `M` is a surjective local diffeomorphism, and local diffeomorphisms preserve interior points.
So the mapping torus has no boundary when `M` has none. The point of the statement is that the
manifold `M` need only be boundaryless itself; its model with corners `I` may have a boundary.

## Main results

* `TauCeti.SmoothMappingTorus.boundarylessManifold`: the mapping torus of a `C^n` diffeomorphism,
  `n ≠ 0`, of a boundaryless manifold is boundaryless.
* `TauCeti.SmoothMappingTorus.instBoundarylessManifold`: the instance for smooth diffeomorphisms.
-/

public section

open Function
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [LocallyCompactSpace M] [BoundarylessManifold I M]

/-- The mapping torus of a `C^n` diffeomorphism, `n ≠ 0`, of a boundaryless manifold is
boundaryless. -/
theorem boundarylessManifold {n : ℕ∞ω} [IsManifold I n M] (hn : n ≠ 0) (φ : M ≃ₘ^n⟮I, I⟯ M) :
    BoundarylessManifold (𝓘(ℝ).prod I) (SmoothMappingTorus φ) where
  isInteriorPoint' y := by
    have : IsManifold (𝓘(ℝ).prod I) n (SmoothMappingTorus φ) := inferInstance
    obtain ⟨p, rfl⟩ := uncurry_mk_surjective φ y
    exact ((isLocalDiffeomorph_uncurry_mk φ p).isInteriorPoint_iff hn).1
      BoundarylessManifold.isInteriorPoint

/-- The mapping torus of a smooth diffeomorphism of a boundaryless manifold is boundaryless. -/
instance instBoundarylessManifold [IsManifold I ∞ M] (φ : M ≃ₘ⟮I, I⟯ M) :
    BoundarylessManifold (𝓘(ℝ).prod I) (SmoothMappingTorus φ) :=
  boundarylessManifold (by simp) φ

end SmoothMappingTorus

end TauCeti
