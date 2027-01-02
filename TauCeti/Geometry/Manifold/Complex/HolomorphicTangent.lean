/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Symplectic.Complex.Intertwining

/-!
# Holomorphicity via the complexified differential

The holomorphic tangent space is the `i`-eigenspace of the complexified almost complex
structure. Preservation of this space characterizes pseudoholomorphicity for real
differentiable maps. For the structures induced by complex atlases this tests holomorphicity
without choosing charts.
-/

public section

namespace TauCeti

open Module.End SmoothAlmostComplexStructure
open scoped _root_.Manifold ContDiff ComplexManifold

/-- Pseudoholomorphicity at a point is real differentiability there together with
preservation of the holomorphic tangent space by the complexified differential. -/
theorem isPseudoholomorphicAt_iff_mdifferentiableAt_and_mapsTo_eigenspace_I
    {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    {J : SmoothAlmostComplexStructure I M} {K : SmoothAlmostComplexStructure I' N}
    {f : M → N} {x : M} :
    IsPseudoholomorphicAt J K f x ↔ MDifferentiableAt I I' f x ∧
      Set.MapsTo ((mfderiv I I' f x).toLinearMap.baseChange ℂ)
        (eigenspace ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ) Complex.I)
        (eigenspace ((K.almostComplexStructureAt (f x)).toLinearMap.baseChange ℂ) Complex.I) := by
  rw [isPseudoholomorphicAt_iff_mfderiv, ← isComplexLinearMap_iff_mapsTo_eigenspace_I,
    isComplexLinearMap_iff_apply]
  simp only [almostComplexStructureAt_apply, ContinuousLinearMap.coe_coe]

/-- A real differentiable map between complex manifolds is holomorphic exactly when
its complexified real differential sends `T^(1,0)` into `T^(1,0)` at every point. -/
theorem _root_.MDifferentiable.mdifferentiable_complex_iff_mapsTo_eigenspace_I
    {E E' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    {f : M → N} (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E') f) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f ↔ ∀ x,
      Set.MapsTo ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x).toLinearMap.baseChange ℂ)
        (eigenspace (((ofComplexManifold E M).almostComplexStructureAt x).toLinearMap.baseChange ℂ)
          Complex.I)
        (eigenspace
          (((ofComplexManifold E' N).almostComplexStructureAt (f x)).toLinearMap.baseChange ℂ)
          Complex.I) := by
  refine forall_congr' fun x ↦ ?_
  rw [← isPseudoholomorphicAt_ofComplexManifold_iff,
    isPseudoholomorphicAt_iff_mdifferentiableAt_and_mapsTo_eigenspace_I,
    and_iff_right (hf x)]

end TauCeti
