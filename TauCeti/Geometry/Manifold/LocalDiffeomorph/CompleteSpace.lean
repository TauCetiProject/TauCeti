/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Completeness of the model spaces of locally diffeomorphic manifolds

The differential of a local diffeomorphism at a point is a continuous linear equivalence of the
model vector spaces, so one of them is complete exactly when the other is
(`IsLocalDiffeomorphAt.completeSpace_iff`, `Diffeomorph.completeSpace_iff`).
-/

public section

open scoped ContDiff Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞ω}

/-- The model spaces of two manifolds related by a `C^n` local diffeomorphism at a point, `n ≠ 0`,
are complete at the same time. -/
theorem IsLocalDiffeomorphAt.completeSpace_iff {f : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I J n f x) (hn : n ≠ 0) : CompleteSpace E ↔ CompleteSpace F :=
  -- The tangent spaces are the model spaces by definition.
  let A : E ≃L[𝕜] F := hf.mfderivToContinuousLinearEquiv hn
  completeSpace_congr (e := A.toEquiv) A.isUniformEmbedding

/-- The model spaces of two diffeomorphic nonempty manifolds are complete at the same time. -/
theorem Diffeomorph.completeSpace_iff (Φ : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) [Nonempty M] :
    CompleteSpace E ↔ CompleteSpace F :=
  (Φ.isLocalDiffeomorph (Classical.arbitrary M)).completeSpace_iff hn
