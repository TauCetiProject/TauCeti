/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure

/-!
# Holomorphic embeddings

`HolomorphicEmbedding` combines `Manifold.IsSmoothEmbedding` on the underlying real manifolds
with `IsPseudoholomorphic` for their canonical `SmoothAlmostComplexStructure.ofComplexManifold`.
The criterion `holomorphicEmbedding_iff_smoothEmbedding_and_mdifferentiable` expresses the
compatibility condition as complex manifold differentiability.
-/

public section

open Manifold
open scoped ContDiff TauCeti.ComplexManifold

namespace TauCeti

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

/-- A `HolomorphicEmbedding` between complex manifolds is a real smooth embedding whose
differential intertwines the canonical almost complex structures. -/
def HolomorphicEmbedding (f : M → N) : Prop :=
  IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f ∧
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold E M)
      (SmoothAlmostComplexStructure.ofComplexManifold F N) f

/-- `HolomorphicEmbedding` is the conjunction of real smooth embedding and
pseudoholomorphicity for the canonical almost complex structures. -/
@[simp]
theorem HolomorphicEmbedding_iff (f : M → N) :
    HolomorphicEmbedding E F f ↔ IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold E M)
        (SmoothAlmostComplexStructure.ofComplexManifold F N) f := Iff.rfl

/-- A map between complex manifolds is a `HolomorphicEmbedding` exactly when it is a smooth
embedding of the underlying real manifolds and is complex `MDifferentiable`. -/
theorem holomorphicEmbedding_iff_smoothEmbedding_and_mdifferentiable (f : M → N) :
    HolomorphicEmbedding E F f ↔
      IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f ∧ MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) f := by
  have h : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold E M)
      (SmoothAlmostComplexStructure.ofComplexManifold F N) f ↔
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) f := isPseudoholomorphic_ofComplexManifold_iff
  exact (HolomorphicEmbedding_iff E F f).trans (and_congr Iff.rfl h)

end TauCeti
