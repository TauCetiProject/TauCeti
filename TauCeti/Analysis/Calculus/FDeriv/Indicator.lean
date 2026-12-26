/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Derivatives of a family cut off along a set of indices

Let `f i` be a family of maps with derivatives `f' i y` at every point `y`. Replacing both the maps
and their derivatives by `0` for the indices `i` outside a set `s` keeps the derivatives
(`TauCeti.hasFDerivAt_indicator_apply`): for `i ∈ s` nothing changes, and for `i ∉ s` the map is
the constant `0`, with derivative `0`. This is how data controlled only over `s` are extended to
data controlled for every index.
-/

public section

open Set

namespace TauCeti

/-- Replacing a family of maps `f i` and their derivatives `f' i y` by `0` for the indices `i ∉ s`
keeps the derivatives: if `f i` has derivative `f' i y` at `y` whenever `i ∈ s`, then
`s.indicator f i` has derivative `s.indicator f' i y` at `y`. -/
theorem hasFDerivAt_indicator_apply {ι 𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set ι}
    {f : ι → E → F} {f' : ι → E → E →L[𝕜] F} {i : ι} {y : E}
    (hf : i ∈ s → HasFDerivAt (f i) (f' i y) y) :
    HasFDerivAt (s.indicator f i) (s.indicator f' i y) y := by
  by_cases hi : i ∈ s
  · simpa only [indicator_of_mem hi] using hf hi
  · rw [indicator_of_notMem hi, indicator_of_notMem hi]
    exact hasFDerivAt_const 0 y

end TauCeti
