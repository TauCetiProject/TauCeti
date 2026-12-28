/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Bounded affine subspaces

Over a nontrivially normed field, a bounded affine subspace of a normed affine space
has at most one point. Thus an affine subspace containing two distinct points extends
outside every compact set.
-/

public section

/-- A bounded affine subspace over a nontrivially normed field contains at most one point. -/
theorem AffineSubspace.subsingleton_of_isBounded {𝕜 V P : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [MetricSpace P] [NormedAddTorsor V P]
    (A : AffineSubspace 𝕜 P) (h : Bornology.IsBounded (A : Set P)) :
    (A : Set P).Subsingleton := by
  intro x hx y hy
  by_contra hne
  exact NormedSpace.unbounded_univ 𝕜 𝕜
    (((antilipschitzWith_lineMap (𝕜 := 𝕜) hne).isBounded_preimage h).subset
      fun r _ ↦ AffineMap.lineMap_mem r hx hy)
