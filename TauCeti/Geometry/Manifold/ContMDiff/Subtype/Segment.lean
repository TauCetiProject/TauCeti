/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc
import TauCeti.Analysis.Convex.Segment.Connected
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Functions constant along the smooth affine paths of an open set

The segment between two points of an open subset `U` of a real normed space, when it lies in `U`,
is traced by the affine path `t ↦ u + t • (v - u)`, a smooth map from the interval `[0, 1]` into
the open submanifold `U`. So a function on a preconnected `U` which agrees at the two ends of every
such path is constant, by `IsPreconnected.apply_eq_of_segment_subset`. This is the form in which
homotopy invariance along these paths gives constancy over a connected open set.

## Main results

* `IsPreconnected.apply_eq_of_affine_path`: a function on a preconnected open subset of a real
  normed space which agrees at the two ends of every smooth affine path `[0, 1] → U` is constant.
-/

public section

open Set TopologicalSpace
open scoped ContDiff Manifold

/-- **Constancy along affine paths.** A function on a preconnected open subset `U` of a real normed
space which takes the same value at the two ends `γ 0 = u` and `γ 1 = v` of every smooth affine path
`γ t = u + t • (v - u)` from `[0, 1]` into `U` is constant. -/
theorem IsPreconnected.apply_eq_of_affine_path {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Opens E} (hU : IsPreconnected (U : Set E)) {X : Type*} {f : U → X}
    (hf : ∀ (u v : U) (γ : Icc (0 : ℝ) 1 → U), ContMDiff (𝓡∂ 1) 𝓘(ℝ, E) ∞ γ → γ 0 = u →
      γ 1 = v → (∀ t, (γ t : E) = (u : E) + (t : ℝ) • ((v : E) - u)) → f u = f v)
    (u v : U) : f u = f v := by
  refine hU.apply_eq_of_segment_subset U.isOpen (fun u v huv ↦ ?_) u v
  have hmem (t : Icc (0 : ℝ) 1) : (u : E) + (t : ℝ) • ((v : E) - u) ∈ U :=
    huv (segment_eq_image' ℝ (u : E) v ▸ ⟨t, t.property, rfl⟩)
  refine hf u v (fun t ↦ ⟨_, hmem t⟩) ((TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1 ?_)
    (Subtype.ext (by simp)) (Subtype.ext (by simp)) fun _ ↦ rfl
  exact (contDiff_const.add (contDiff_id.smul contDiff_const) : ContDiff ℝ ∞
    fun t : ℝ ↦ (u : E) + t • ((v : E) - u)).contMDiff.comp contMDiff_subtypeVal_Icc
