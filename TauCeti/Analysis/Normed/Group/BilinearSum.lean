/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Bilinear maps at two finite sums

A bilinear map `B` with values in a seminormed group is expanded at two finite sums and bounded by
the triangle inequality: if `‖B (a j) (b k)‖ₑ ≤ I j k`, then the extended norm of
`B (∑ j ∈ s, a j) (∑ k ∈ t, b k)` is at most `∑' j, ∑' k, I j k`, a bound that does not depend on
the finite sets `s` and `t` (`LinearMap.eNorm_apply_sum_sum_le_tsum_tsum`).
-/

public section

open scoped ENNReal

/-- If `‖B (a j) (b k)‖ₑ ≤ I j k` for `j ∈ s` and `k ∈ t`, the extended norm of the bilinear map `B`
at the sums of the `a j` and the `b k` over `s` and `t` is at most `∑' j, ∑' k, I j k`. -/
theorem LinearMap.eNorm_apply_sum_sum_le_tsum_tsum {R M N E ι κ : Type*} [CommSemiring R]
    [AddCommMonoid M] [AddCommMonoid N] [SeminormedAddCommGroup E] [Module R M] [Module R N]
    [Module R E] (B : M →ₗ[R] N →ₗ[R] E) {a : ι → M} {b : κ → N} {I : ι → κ → ℝ≥0∞}
    {s : Finset ι} {t : Finset κ} (h : ∀ j ∈ s, ∀ k ∈ t, ‖B (a j) (b k)‖ₑ ≤ I j k) :
    ‖B (∑ j ∈ s, a j) (∑ k ∈ t, b k)‖ₑ ≤ ∑' j, ∑' k, I j k := by
  rw [_root_.map_sum B, LinearMap.sum_apply]
  refine (eNorm_sum_le _ _).trans
    ((Finset.sum_le_sum fun j hj ↦ ?_).trans (sum_le_tsum s))
  rw [_root_.map_sum]
  exact (eNorm_sum_le _ _).trans
    ((Finset.sum_le_sum fun k hk ↦ h j hj k hk).trans (sum_le_tsum t))
