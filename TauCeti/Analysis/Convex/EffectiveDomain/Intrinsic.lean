/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Intrinsic

/-!
# The value `⊥` on the relative interior of the effective domain

On a real topological vector space, a function `f : E → EReal` with convex real epigraph that
takes the value `⊥` somewhere is `⊥` at every point of the relative interior
`intrinsicInterior ℝ` of its effective domain `{x | f x ≠ ⊤}`
(`Convex.apply_eq_bot_of_mem_intrinsicInterior`): every such point lies inside a segment of the
domain starting at a point where `f` is `⊥`.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, Theorem 7.2.
-/

public section

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {f : E → EReal}

/-- A function with convex real epigraph that takes the value `⊥` somewhere is `⊥` at every point
of the relative interior of its effective domain. -/
theorem _root_.Convex.apply_eq_bot_of_mem_intrinsicInterior
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {z x : E} (hz : f z = ⊥)
    (hx : x ∈ intrinsicInterior ℝ {x | f x ≠ ⊤}) : f x = ⊥ := by
  -- `x` lies inside a segment of the domain starting at `z`.
  obtain ⟨w, hw, a, b, ha, hb, hab, rfl⟩ :=
    exists_mem_and_mem_openSegment_of_mem_intrinsicInterior hx (y := z)
      (subset_affineSpan ℝ _ (by simp [hz]))
  exact hf.apply_smul_add_smul_eq_bot_of_convex_epigraph hz hw ha hb.le hab

end TauCeti
