/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinate bounds for compactly supported functions

A compactly supported function on finite-dimensional real Euclidean space vanishes outside a
coordinate cube. No continuity or topology on the codomain is needed. This provides coordinate
bounds when decomposing the support into lattice cells.
-/

public section

/-- A compactly supported function on real Euclidean space vanishes whenever some coordinate
has absolute value greater than a fixed positive bound. -/
theorem HasCompactSupport.exists_pos_eq_zero_of_lt_abs_apply {ι α : Type*}
    [Finite ι] [Zero α] {f : EuclideanSpace ℝ ι → α} (hf : HasCompactSupport f) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, (∃ i, M < |x i|) → f x = 0 := by
  let := Fintype.ofFinite ι
  obtain ⟨M, hM, hm⟩ := hf.exists_pos_le_norm
  refine ⟨M, hM, fun x ⟨i, hi⟩ ↦ hm x (hi.le.trans ?_)⟩
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

