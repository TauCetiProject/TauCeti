/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Continuity of a product at the zeros of the scalar factor

A product `c • g` of a continuous scalar function `c` and a vector-valued function `g` is continuous
as soon as `g` is continuous where `c` does not vanish and bounded near the zeros of `c`. At those
zeros `g` need not be continuous, and its values there do not matter.

## Main results

* `Continuous.smul_of_continuousOn_of_isBoundedUnder`: the statement above.
-/

public section

open Filter
open scoped Topology

/-- If `c` is continuous, `g` is continuous on the set where `c` does not vanish, and `g` is bounded
near every zero of `c`, then `c • g` is continuous. -/
theorem Continuous.smul_of_continuousOn_of_isBoundedUnder {X 𝕜 H : Type*} [TopologicalSpace X]
    [NormedRing 𝕜] [SeminormedAddCommGroup H] [Module 𝕜 H] [IsBoundedSMul 𝕜 H] {c : X → 𝕜}
    {g : X → H} (hc : Continuous c) (hg : ContinuousOn g {x | c x ≠ 0})
    (hbdd : ∀ x, c x = 0 → IsBoundedUnder (· ≤ ·) (𝓝 x) (Norm.norm ∘ g)) :
    Continuous fun x ↦ c x • g x := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases hx : c x = 0
  · have h0 : Tendsto c (𝓝 x) (𝓝 0) := hx ▸ hc.tendsto x
    rw [ContinuousAt, hx, zero_smul]
    exact h0.op_zero_isBoundedUnder_le (hbdd x hx) (· • ·) norm_smul_le
  · exact hc.continuousAt.smul
      (hg.continuousAt ((isOpen_ne_fun hc continuous_const).mem_nhds hx))
