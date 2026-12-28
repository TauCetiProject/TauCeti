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
