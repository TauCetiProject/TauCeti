/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints

/-!
# Critical points on an interval

The inclusion of an interval `[a, b]` into `ℝ`, seen as a function on the manifold with boundary
`[a, b]`, has derivative `1` everywhere, so it has no critical point, the two endpoints included.

## Main declarations

* `TauCeti.criticalPoints_subtypeVal_Icc`: the inclusion of an interval has no critical point.
-/

public section

open Set
open scoped Manifold

namespace TauCeti

/-- The inclusion of an interval `[a, b]` into `ℝ` has no critical point, the two endpoints
included. -/
@[simp]
theorem criticalPoints_subtypeVal_Icc {a b : ℝ} [Fact (a < b)] :
    criticalPoints (𝓡∂ 1) (Subtype.val : Icc a b → ℝ) = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  have h := congrArg (· 1) (mem_criticalPoints_iff_mfderiv_eq_zero.1 hz)
  simp only [mfderiv_subtypeVal_Icc_one, zero_apply] at h
  -- The tangent spaces of `ℝ` are `ℝ` itself, with its own unit.
  exact one_ne_zero (α := ℝ) h

end TauCeti
