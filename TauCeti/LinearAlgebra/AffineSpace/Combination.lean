/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators

/-!
# Vectors in the span of the differences of a finite set

In a module `V` over a ring `k`, the `vectorSpan` of a finite set `s` consists of the linear
combinations `∑ x ∈ s, w x • x` whose weights sum to `0`. Mathlib's
`mem_vectorSpan_iff_eq_weightedVSub` gives the same description for an indexed family of points of
an affine space, with weights on a finite subset of the index type; the form here takes the
weights as a function on `V` and sums over `s` itself, as needed to compare the weights of
combinations over a finite set and over a subset of it.

## Main statements

* `TauCeti.mem_vectorSpan_finset_iff`: a vector lies in `vectorSpan k s` exactly when it is
  `∑ x ∈ s, w x • x` for weights `w` with `∑ x ∈ s, w x = 0`.
-/

public section

namespace TauCeti

variable {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]

/-- A vector lies in the `vectorSpan` of a finite set `s` of a module exactly when it is a linear
combination `∑ x ∈ s, w x • x` of the points of `s` whose weights sum to `0`. -/
theorem mem_vectorSpan_finset_iff {s : Finset V} {v : V} :
    v ∈ vectorSpan k (s : Set V) ↔ ∃ w : V → k, ∑ x ∈ s, w x = 0 ∧ ∑ x ∈ s, w x • x = v := by
  classical
  constructor
  · intro hv
    rw [vectorSpan_def] at hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨p, hp, q, hq, rfl⟩ := h
      refine ⟨Pi.single p 1 - Pi.single q 1, ?_, ?_⟩ <;>
        simp [Pi.single_apply, sub_smul, Finset.sum_sub_distrib, Finset.mem_coe.1 hp,
          Finset.mem_coe.1 hq]
    | zero => exact ⟨0, by simp, by simp⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨w₁, hw₁, rfl⟩ := h₁
      obtain ⟨w₂, hw₂, rfl⟩ := h₂
      exact ⟨w₁ + w₂, by simp [Finset.sum_add_distrib, hw₁, hw₂],
        by simp [add_smul, Finset.sum_add_distrib]⟩
    | smul c _ _ h =>
      obtain ⟨w, hw, rfl⟩ := h
      exact ⟨c • w, by simp [← Finset.mul_sum, hw], by simp [mul_smul, Finset.smul_sum]⟩
  · rintro ⟨w, hw, rfl⟩
    obtain rfl | ⟨p, hp⟩ := s.eq_empty_or_nonempty
    · simp
    -- Subtracting `(∑ x ∈ s, w x) • p = 0` writes the sum through the differences `x - p`.
    have h : ∑ x ∈ s, w x • x = ∑ x ∈ s, w x • (x -ᵥ p) := by
      simp [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw]
    rw [h]
    exact sum_mem fun x hx ↦ Submodule.smul_mem _ _ (vsub_mem_vectorSpan k hx hp)

end TauCeti
