/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Smoothness through a closed linear isometric inclusion

For finite orders and `∞`, smoothness can be checked after composing with a linear
isometry whose range is closed. Derivatives remain in the closed range and hence lift,
with their norms and continuity preserved. This gives the smooth alternating-map
pullback needed for differential-form coordinate changes without a characteristic
restriction. The analytic order `ω` is not covered by this criterion.

The main result `LinearIsometry.comp_contDiffOn_iff` states this criterion for `ContDiffOn` on
sets of unique differentiability, and `LinearIsometry.comp_contDiff_iff` is its global case.
`LinearIsometry.comp_contDiffWithinAt_iff` is the pointwise version at a point of a set of unique
differentiability, the form used in manifold charts, and `LinearIsometry.comp_contDiffAt_iff` is
its case on the whole space. `ContDiffOn.of_subtypeVal_comp`, `ContDiff.of_subtypeVal_comp`,
`ContDiffWithinAt.of_subtypeVal_comp` and `ContDiffAt.of_subtypeVal_comp` specialize these
criteria to maps into a closed submodule through `Subtype.val`.
-/

public section

open Filter Set
open scoped Topology ContDiff
noncomputable section
variable {𝕜 D E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A closed linear isometric inclusion reflects finite-order and infinite-order smoothness
on sets of unique differentiability. -/
theorem LinearIsometry.comp_contDiffOn_iff (i : E →ₗᵢ[𝕜] F)
    (hi : IsClosed (range i)) {f : D → E} {s : Set D} (hs : UniqueDiffOn 𝕜 s) {n : ℕ∞} :
    ContDiffOn 𝕜 n (i ∘ f) s ↔ ContDiffOn 𝕜 n f s := by
  constructor
  · intro hf
    have hq := hf.ftaylorSeriesWithin hs
    obtain ⟨_, hp⟩ := i.exists_hasFTaylorSeriesUpToOn_of_comp hq fun m hm x hx v ↦
      hq.apply_mem_of_mapsTo (S := i.toLinearMap.range) hs hi
        (fun y _ ↦ ⟨f y, rfl⟩) m hm hx v
    exact hp.contDiffOn
  · intro hf
    exact i.contDiff.comp_contDiffOn hf

/-- For finite orders and `∞`, a closed linear isometric inclusion reflects smoothness.
No completeness assumption is needed. -/
theorem LinearIsometry.comp_contDiff_iff (i : E →ₗᵢ[𝕜] F)
    (hi : IsClosed (range i)) {f : D → E} {n : ℕ∞} :
    ContDiff 𝕜 n (i ∘ f) ↔ ContDiff 𝕜 n f := by
  simpa only [contDiffOn_univ] using
    i.comp_contDiffOn_iff (f := f) (n := n) hi uniqueDiffOn_univ

/-- Smoothness on a set of unique differentiability is reflected by inclusion into an ambient
normed space for maps with values in a closed submodule. -/
theorem ContDiffOn.of_subtypeVal_comp {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F))
    {s : Set D} (hs : UniqueDiffOn 𝕜 s) {f : D → S} {n : ℕ∞}
    (hf : ContDiffOn 𝕜 n (Subtype.val ∘ f) s) : ContDiffOn 𝕜 n f s :=
  (S.subtypeₗᵢ.comp_contDiffOn_iff (by simpa using hS) hs).1 hf

/-- For finite orders and `∞`, smoothness is reflected by inclusion into an ambient normed space
for maps with values in a closed submodule. -/
theorem ContDiff.of_subtypeVal_comp {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F))
    {f : D → S} {n : ℕ∞} (hf : ContDiff 𝕜 n (Subtype.val ∘ f)) : ContDiff 𝕜 n f :=
  (S.subtypeₗᵢ.comp_contDiff_iff (by simpa using hS)).1 hf

/-- At a point of a set of unique differentiability, a closed linear isometric inclusion reflects
finite-order and infinite-order smoothness within that set. -/
theorem LinearIsometry.comp_contDiffWithinAt_iff (i : E →ₗᵢ[𝕜] F)
    (hi : IsClosed (range i)) {f : D → E} {s : Set D} (hs : UniqueDiffOn 𝕜 s) {x : D}
    (hx : x ∈ s) {n : ℕ∞} :
    ContDiffWithinAt 𝕜 n (i ∘ f) s x ↔ ContDiffWithinAt 𝕜 n f s x := by
  refine ⟨fun hf ↦ contDiffWithinAt_iff_forall_nat_le.2 fun k hk ↦ ?_,
    i.contDiff.comp_contDiffWithinAt⟩
  obtain ⟨u, hu, hxu, hfu⟩ := hf.contDiffOn' (m := k) (mod_cast hk) (by simp)
  rw [insert_eq_of_mem hx] at hfu
  exact (contDiffWithinAt_inter (hu.mem_nhds hxu)).1
    (((i.comp_contDiffOn_iff hi (hs.inter hu)).1 hfu).contDiffWithinAt ⟨hx, hxu⟩)

/-- Smoothness within a set of unique differentiability at a point of that set is reflected by
inclusion into an ambient normed space for maps with values in a closed submodule. -/
theorem ContDiffWithinAt.of_subtypeVal_comp {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F))
    {s : Set D} (hs : UniqueDiffOn 𝕜 s) {f : D → S} {x : D} (hx : x ∈ s) {n : ℕ∞}
    (hf : ContDiffWithinAt 𝕜 n (Subtype.val ∘ f) s x) : ContDiffWithinAt 𝕜 n f s x :=
  (S.subtypeₗᵢ.comp_contDiffWithinAt_iff (by simpa using hS) hs hx).1 hf

/-- At a point, a closed linear isometric inclusion reflects finite-order and infinite-order
smoothness. -/
theorem LinearIsometry.comp_contDiffAt_iff (i : E →ₗᵢ[𝕜] F)
    (hi : IsClosed (range i)) {f : D → E} {x : D} {n : ℕ∞} :
    ContDiffAt 𝕜 n (i ∘ f) x ↔ ContDiffAt 𝕜 n f x := by
  simpa only [contDiffWithinAt_univ] using
    i.comp_contDiffWithinAt_iff (f := f) (n := n) hi uniqueDiffOn_univ (mem_univ x)

/-- For finite orders and `∞`, smoothness at a point is reflected by inclusion into an ambient
normed space for maps with values in a closed submodule. -/
theorem ContDiffAt.of_subtypeVal_comp {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F))
    {f : D → S} {x : D} {n : ℕ∞} (hf : ContDiffAt 𝕜 n (Subtype.val ∘ f) x) :
    ContDiffAt 𝕜 n f x :=
  (S.subtypeₗᵢ.comp_contDiffAt_iff (by simpa using hS)).1 hf
