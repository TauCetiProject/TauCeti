/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Smooth functions with a prescribed zero set below a positive function

On a Hausdorff σ-compact manifold over a finite-dimensional real model with corners, every closed
set `C` is the zero set of a smooth nonnegative function lying strictly below any prescribed
continuous positive function `ε` (`IsClosed.exists_contMDiff_nonneg_lt_and_eq_zero_iff`). It is
Mathlib's cutoff `exists_contMDiff_zero_iff_one_iff_of_isClosed`, with values in `[0, 1]` and
zero set `C`, multiplied by a smooth function with values in `(0, ε)`, which exists by
`exists_contMDiffMap_forall_mem_convex_of_local_const`.

Such a cutoff `β` keeps a relative perturbation `x ↦ f x + β x • p` of a map `f` into a normed
space within `ε` of `f` for every `‖p‖ ≤ 1`, also when the manifold is not compact, while leaving
`f` unchanged exactly on `C`.
-/

public section

open Set Filter
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

/-- **A smooth function with prescribed zero set below a positive function.** On a Hausdorff
σ-compact manifold over a finite-dimensional real model with corners, for a closed set `C` and a
continuous function `ε > 0`, there is a `C^n` function `β` with `0 ≤ β x < ε x` for every `x`,
vanishing exactly on `C`. -/
theorem IsClosed.exists_contMDiff_nonneg_lt_and_eq_zero_iff (n : ℕ∞) {C : Set M} (hC : IsClosed C)
    {ε : M → ℝ} (hε : Continuous ε) (hε_pos : ∀ x, 0 < ε x) :
    ∃ β : M → ℝ, CMDiff n β ∧ (∀ x, 0 ≤ β x) ∧ (∀ x, β x < ε x) ∧ ∀ x, β x = 0 ↔ x ∈ C := by
  obtain ⟨β₀, hβ₀, hβ₀I, hβ₀C, -⟩ :=
    exists_contMDiff_zero_iff_one_iff_of_isClosed I (n := n) hC isClosed_empty (disjoint_empty C)
  -- A smooth `δ` with `0 < δ < ε`: near `x`, the constant `ε x / 2` lies in `(0, ε)`.
  obtain ⟨δ, hδ⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const I (n := n)
    (t := fun x ↦ Ioo 0 (ε x)) (fun _ ↦ convex_Ioo _ _) fun x ↦ ⟨ε x / 2,
      hε.continuousAt.eventually_const_lt (half_lt_self (hε_pos x)) |>.mono
        fun _ hy ↦ ⟨half_pos (hε_pos x), hy⟩⟩
  have hβ₀mem (x : M) : β₀ x ∈ Icc 0 1 := hβ₀I (mem_range_self x)
  refine ⟨fun x ↦ δ x * β₀ x, δ.contMDiff.mul hβ₀,
    fun x ↦ mul_nonneg (hδ x).1.le (hβ₀mem x).1,
    fun x ↦ (mul_le_of_le_one_right (hδ x).1.le (hβ₀mem x).2).trans_lt (hδ x).2, fun x ↦ ?_⟩
  rw [hβ₀C]
  exact mul_eq_zero.trans (or_iff_right (hδ x).1.ne')
