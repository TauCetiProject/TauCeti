/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Immersion

/-!
# Holomorphic embeddings

`isSmoothEmbedding_iff_isSmoothEmbedding_restrictScalars_and_mdifferentiable` characterizes
complex smooth embeddings into finite-dimensional manifolds using the underlying real smooth
embedding and complex manifold differentiability. It adds topological embedding to both sides of
`isImmersion_iff_isImmersion_restrictScalars_and_mdifferentiable`.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005, Section 2.1.
-/

public section

open Manifold
open scoped ContDiff

namespace TauCeti

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℂ E H} {J : ModelWithCorners ℂ F G}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

/-- Between complex manifolds with boundaryless models and finite-dimensional target model,
a map is a `C^n` complex embedding for `n ≠ 0` exactly when it is a `C^n` embedding of the
underlying real manifolds and is complex `MDifferentiable`. -/
theorem isSmoothEmbedding_iff_isSmoothEmbedding_restrictScalars_and_mdifferentiable
    {f : M → N} {n : ℕ∞ω} (hn : n ≠ 0) :
    IsSmoothEmbedding I J n f ↔
      IsSmoothEmbedding (I.restrictScalars ℝ) (J.restrictScalars ℝ) n f ∧
        MDifferentiable I J f := by
  have h := isImmersion_iff_isImmersion_restrictScalars_and_mdifferentiable (I := I) (J := J)
    (f := f) hn
  constructor
  · intro hf
    obtain ⟨hi, hd⟩ := h.mp hf.isImmersion
    exact ⟨⟨hi, hf.isEmbedding⟩, hd⟩
  · rintro ⟨hf, hd⟩
    exact ⟨h.mpr ⟨hf.isImmersion, hd⟩, hf.isEmbedding⟩

end TauCeti
