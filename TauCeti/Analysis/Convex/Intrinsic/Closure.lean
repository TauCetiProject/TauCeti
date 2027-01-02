/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic

/-!
# Closure of the intrinsic interior of a convex set

The open segment from a point of the intrinsic interior to a point of the set stays in the
intrinsic interior and approaches its endpoint.

A convex set `C` in a finite-dimensional space with `-C = C` contains `r • x` for every `x` in its
closure and every `r` with `|r| < 1` (`Convex.smul_mem_of_mem_closure`), since `0` is in its
intrinsic interior.
-/

public section

open Set

/-- A convex set with nonempty intrinsic interior is contained in the closure of its
intrinsic interior. -/
theorem Convex.subset_closure_intrinsicInterior {𝕜 E : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
    {C : Set E} (hC : Convex 𝕜 C) (hne : (intrinsicInterior 𝕜 C).Nonempty) :
    C ⊆ closure (intrinsicInterior 𝕜 C) := by
  have : IsTopologicalAddGroup E := { toContinuousNeg := .of_continuousConstSMul 𝕜 E }
  obtain ⟨x, hx⟩ := hne
  intro y hy
  exact closure_mono
    (hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
      (subset_intrinsicClosure hy))
    (segment_subset_closure_openSegment (right_mem_segment 𝕜 x y))

/-- If `C` is a convex set in a finite-dimensional space that is symmetric about `0`, then
`r • x ∈ C` for every `x` in the closure of `C` and every real `r` with `|r| < 1`. -/
theorem Convex.smul_mem_of_mem_closure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {C : Set E} (hC : Convex ℝ C) (hneg : ∀ y ∈ C, -y ∈ C) {x : E}
    (hx : x ∈ closure C) {r : ℝ} (hr : |r| < 1) : r • x ∈ C := by
  obtain ⟨y, hy⟩ := (closure_nonempty_iff.1 ⟨x, hx⟩).intrinsicInterior hC
  have h0 : (0 : E) ∈ intrinsicInterior ℝ C :=
    hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hy
      (subset_intrinsicClosure (hneg y (intrinsicInterior_subset hy)))
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩
  have key {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) : t • x ∈ C := by
    rcases ht₀.eq_or_lt with rfl | ht₀
    · simpa using intrinsicInterior_subset h0
    refine intrinsicInterior_subset
      (hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior h0
        (intrinsicClosure_eq_closure ℝ C ▸ hx) ⟨1 - t, t, sub_pos.2 ht₁, ht₀, by ring, by simp⟩)
  rcases le_total 0 r with h | h
  · exact key h (abs_lt.1 hr).2
  · simpa using hneg _ (key (neg_nonneg.2 h) (by linarith [(abs_lt.1 hr).1]))
