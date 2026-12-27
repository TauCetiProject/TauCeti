/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SupportFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TauCeti.Analysis.Calculus.BumpFunction.Semiconcavity

/-!
# Smooth convex approximation of support functions

The support function of a bounded set in a finite-dimensional real inner product space is convex
and Lipschitz. There are smooth convex functions uniformly close to it on the whole space, to any
prescribed accuracy (`Bornology.IsBounded.exists_contDiff_convexOn_abs_sub_realSupportFunction_le`).
They are obtained by mollification.
-/

public section

open Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The support function of a bounded set is uniformly approximated on the whole space, to any
prescribed accuracy `ε > 0`, by smooth convex functions. -/
theorem Bornology.IsBounded.exists_contDiff_convexOn_abs_sub_realSupportFunction_le
    [FiniteDimensional ℝ E] {K : Set E} (hK : Bornology.IsBounded K) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧ ConvexOn ℝ univ u ∧
      ∀ x, |u x - realSupportFunction K x| ≤ ε := by
  obtain ⟨L, hL⟩ := hK.exists_lipschitzWith_realSupportFunction
  obtain ⟨u, hu, -, hd, hconv⟩ := hL.exists_contDiff_lipschitzWith_dist_lt_convexOn convex_univ
    hK.convexOn_realSupportFunction one_pos (subset_univ _) hε
  exact ⟨u, hu, hconv, fun x => by simpa only [Real.dist_eq] using (hd x).le⟩
