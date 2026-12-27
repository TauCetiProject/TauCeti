/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import TauCeti.Order.Filter.Extr
import TauCeti.Analysis.Convex.Segment.Basic

/-!
# Quasiconvex and quasiconcave functions

A function quasiconvex on `s` is bounded on each segment between two points of `s` by the larger
of its values at the endpoints (`QuasiconvexOn.le_max_of_mem_segment`), and in a linearly ordered
field likewise on each interval `[x, z]` with `x, z ∈ s` (`QuasiconvexOn.le_max_of_mem_Icc`).
These are the quasiconvex counterparts of Mathlib's `ConvexOn.le_max_of_mem_segment` and
`ConvexOn.le_max_of_mem_Icc`.

For a codirected target, quasiconcavity forces the domain to be convex, so it fails on every
finite set with at least two points (`Set.Nontrivial.not_quasiconcaveOn_of_finite`). The feasible
maximizers of a quasiconcave payoff form a convex set (`QuasiconcaveOn.convex_argmaxCorr`).
-/

public section

/-- A quasiconvex function is bounded on a segment by the larger of its values at the
endpoints. -/
theorem QuasiconvexOn.le_max_of_mem_segment {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [LinearOrder β] {s : Set E} {f : E → β} {x y z : E}
    (hf : QuasiconvexOn 𝕜 s f) (hx : x ∈ s) (hz : z ∈ s) (hy : y ∈ segment 𝕜 x z) :
    f y ≤ max (f x) (f z) :=
  ((hf (max (f x) (f z))).segment_subset ⟨hx, le_max_left _ _⟩ ⟨hz, le_max_right _ _⟩ hy).2

/-- A function quasiconvex on a set `s` of a linearly ordered field is bounded on an interval
`[x, z]` with `x, z ∈ s` by the larger of its values at the endpoints. -/
theorem QuasiconvexOn.le_max_of_mem_Icc {𝕜 β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [LinearOrder β] {s : Set 𝕜} {f : 𝕜 → β} {x y z : 𝕜}
    (hf : QuasiconvexOn 𝕜 s f) (hx : x ∈ s) (hz : z ∈ s) (hy : y ∈ Set.Icc x z) :
    f y ≤ max (f x) (f z) :=
  hf.le_max_of_mem_segment hx hz (Icc_subset_segment hy)

/-- The feasible maximizers of a payoff that is quasiconcave on the feasible set form a convex
set. -/
theorem QuasiconcaveOn.convex_argmaxCorr {α 𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [Preorder β] {φ : α → Set E} {f : α → E → β} {x : α}
    (hf : QuasiconcaveOn 𝕜 (φ x) (f x)) : Convex 𝕜 (TauCeti.argmaxCorr φ f x) := by
  rw [TauCeti.argmaxCorr_def]
  intro y hy z hz a b ha hb hab
  -- The combination lies in the superlevel set at the payoff of each feasible point.
  have h (t : E) (ht : t ∈ φ x) := hf _ ⟨hy.1, hy.2 t ht⟩ ⟨hz.1, hz.2 t ht⟩ ha hb hab
  exact ⟨(h y hy.1).1, fun t ht ↦ (h t ht).2⟩

/-- No function into a codirected order is quasiconcave on a finite set with at least two points
of a vector space. -/
theorem Set.Nontrivial.not_quasiconcaveOn_of_finite {𝕜 E β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [LE β] [IsCodirectedOrder β]
    {s : Set E} (hs : s.Nontrivial) (hfin : s.Finite) (f : E → β) : ¬ QuasiconcaveOn 𝕜 s f :=
  fun hf ↦ hf.convex.infinite_of_nontrivial hs hfin
