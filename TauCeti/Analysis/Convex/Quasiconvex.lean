/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Module.DiamFrontier

/-!
# Quasiconvex functions on segments and bounded sets

A function quasiconvex on `s` is bounded on each segment between two points of `s` by the larger
of its values at the endpoints (`QuasiconvexOn.le_max_of_mem_segment`), and in a linearly ordered
field likewise on each interval `[x, z]` with `x, z ∈ s` (`QuasiconvexOn.le_max_of_mem_Icc`).
These are the quasiconvex counterparts of Mathlib's `ConvexOn.le_max_of_mem_segment` and
`ConvexOn.le_max_of_mem_Icc`.

A function quasiconvex on the closure of a bounded set in a nontrivial real normed space is at most
`c` there as soon as it is at most `c` on the frontier (`QuasiconvexOn.le_of_forall_frontier_le`).
For a convex function, apply this to `ConvexOn.quasiconvexOn`.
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

/-- **The maximum principle for quasiconvex functions.** On the closure of a bounded subset of a
nontrivial real normed space, a quasiconvex function is at most any bound of its values on the
frontier. No continuity is assumed. -/
theorem QuasiconvexOn.le_of_forall_frontier_le {E β : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] [LE β] {s : Set E} {f : E → β} {c : β}
    (hf : QuasiconvexOn ℝ (closure s) f) (hs : Bornology.IsBounded s)
    (h : ∀ z ∈ frontier s, f z ≤ c) {x : E} (hx : x ∈ closure s) : f x ≤ c := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  -- The line through `x` with direction `v` meets the frontier on both sides of `x`.
  have key (w : E) (hw : w ≠ 0) : ∃ t : ℝ, 0 ≤ t ∧ x + t • w ∈ {y ∈ closure s | f y ≤ c} := by
    obtain ⟨t, ht, hz⟩ := hs.closure.exists_add_smul_mem_frontier hx hw
    have hz' := frontier_closure_subset hz
    exact ⟨t, ht, frontier_subset_closure hz', h _ hz'⟩
  obtain ⟨a, ha, hya⟩ := key v hv
  obtain ⟨b, hb, hyb⟩ := key (-v) (neg_ne_zero.2 hv)
  refine ((hf c).segment_subset hya hyb (mem_segment_iff_sameRay.2 ?_)).2
  simpa using ((SameRay.refl v).nonneg_smul_left ha).nonneg_smul_right hb
