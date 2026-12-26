/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The mean value theorem for components of a vector-valued map

A map `g : E → F` into a real inner product space has no mean value equality, but each of its
components `⟪g ·, w⟫` does: if `g` has derivative `H z` within a convex set `s` at every point of
`s`, then for `x, y ∈ s` the change `⟪g x - g y, w⟫` equals `⟪H z (x - y), w⟫` for some `z` on the
segment from `y` to `x` (`Convex.exists_inner_sub_eq`). Only derivatives within `s` enter, so `s`
need not be open.
-/

public section

open Set
open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {s : Set E} {g : E → F} {H : E → E →L[ℝ] F} {x y : E}

/-- **The mean value theorem for `⟪g ·, w⟫` on a convex set.** If `g` has derivative `H z` within
the convex set `s` at every `z ∈ s`, then for `x, y ∈ s` the change of `⟪g ·, w⟫` from `y` to `x`
is `⟪H z (x - y), w⟫` for some `z` on the segment from `y` to `x`. -/
theorem Convex.exists_inner_sub_eq (hs : Convex ℝ s) (hH : ∀ x ∈ s, HasFDerivWithinAt g (H x) s x)
    (hx : x ∈ s) (hy : y ∈ s) (w : F) :
    ∃ z ∈ segment ℝ y x, ⟪g x - g y, w⟫_ℝ = ⟪H z (x - y), w⟫_ℝ := by
  obtain ⟨z, hz, h⟩ := domain_mvt (f := fun u ↦ innerSL ℝ w (g u))
    (f' := fun z ↦ (innerSL ℝ w).comp (H z))
    (fun z hz ↦ (innerSL ℝ w).hasFDerivAt.comp_hasFDerivWithinAt z (hH z hz)) hs hy hx
  exact ⟨z, hz, by simpa [inner_sub_right, real_inner_comm w] using h⟩
