/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
import TauCeti.Analysis.Convex.Segment.Basic

/-!
# Lines through convex sets

A line that is in a convex set at two times is in the set at all times in between
(`Convex.add_smul_mem_of_mem_uIcc`). Mathlib's `Convex.add_smul_mem` is the case of a time in the
unit interval.
-/

public section

open Set

/-- If a line `t ↦ p + t • v` is in a convex set at the times `0` and `t`, in either order, then it
is in the set at every time `u` in between. -/
theorem Convex.add_smul_mem_of_mem_uIcc {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] {s : Set E} (hs : Convex 𝕜 s)
    {p v : E} {t u : 𝕜} (h₀ : p ∈ s) (ht : p + t • v ∈ s) (hu : u ∈ uIcc 0 t) :
    p + u • v ∈ s :=
  hs.segment_subset h₀ ht (by simpa using TauCeti.add_smul_mem_segment (p := p) (v := v) hu)
