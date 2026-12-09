/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Topology.JordanCurve.Sides
import TauCeti.Analysis.InnerProductSpace.Hemisphere

/-!
# The open hemispheres are sides of the equator

In the unit sphere of a real inner product space, the open hemispheres around `p` and `-p` are a
pair of sides of the equator `{x | ⟪x, p⟫ = 0}` in the sense of `TauCeti.IsSidePair`
(`TauCeti.isSidePair_setOf_inner_eq_zero`). The closure conditions come from
`TauCeti.frontier_setOf_inner_nonneg`: the equator is the frontier of each closed hemisphere.

This is kept apart from `TauCeti/Analysis/InnerProductSpace/Hemisphere.lean` so that the
hemisphere file, imported throughout the library, does not depend on Jordan curves. It is the model
case of the Jordan separation of the 2-sphere (`TauCeti.hasJordanSeparation_sphere`), where a
homeomorphism of the sphere carries a great circle onto an arbitrary Jordan curve.

## Main results

* `TauCeti.isSidePair_setOf_inner_eq_zero`: the open hemispheres around `p` and `-p` are a pair
  of sides of the equator.
-/

public section

open Metric Set
open scoped RealInnerProductSpace

namespace TauCeti

/-- **The open hemispheres around `p` and `-p` are a pair of sides of the equator.** They are
disjoint open subsets of the unit sphere covering the complement of the equator `{x | ⟪x, p⟫ = 0}`,
and every point of the equator is a limit of points of each of them. -/
theorem isSidePair_setOf_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : sphere (0 : E) 1) :
    IsSidePair {x : sphere (0 : E) 1 | ⟪(x : E), (p : E)⟫ = 0}
      {x | 0 < ⟪(x : E), (p : E)⟫} {x | ⟪(x : E), (p : E)⟫ < 0} := by
  have hc : Continuous fun x : sphere (0 : E) 1 ↦ ⟪(x : E), (p : E)⟫ := by fun_prop
  -- The equator of `q` is the frontier of the closed hemisphere around `q`, hence also of its
  -- complement, the open hemisphere around `-q`.
  have hneg (q : sphere (0 : E) 1) :
      {x : sphere (0 : E) 1 | ⟪(x : E), (q : E)⟫ = 0} ⊆
        closure {x | ⟪(x : E), (q : E)⟫ < 0} := by
    intro x (hx : ⟪(x : E), (q : E)⟫ = 0)
    have : x ∈ frontier {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), (q : E)⟫}ᶜ := by
      rw [frontier_compl, frontier_setOf_inner_nonneg, range_equatorInclusion]
      simp [hx]
    simpa [compl_ofPred] using frontier_subset_closure this
  refine
    { isOpen_left := isOpen_lt continuous_const hc
      isOpen_right := isOpen_lt hc continuous_const
      disjoint := Set.disjoint_left.2 fun _ (h₁ : 0 < _) (h₂ : _ < 0) ↦ lt_asymm h₁ h₂
      union_eq := Set.ext fun x ↦ ?_
      subset_closure_left := fun x hx ↦ ?_
      subset_closure_right := hneg p }
  · simp only [mem_union, mem_ofPred_eq, mem_compl_iff]
    exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
  · simpa using hneg (-p) (by simpa using hx)

end TauCeti
