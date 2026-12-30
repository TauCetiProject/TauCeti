/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import TauCeti.Analysis.Normed.Module.InfiniteSum
import TauCeti.Analysis.Normed.Module.Dual.Norming

/-!
# Quadratic forms separating the points of a separable set

A separable subset `s` of a real normed space `E` admits a continuous bilinear form `B` on `E`
that is nonnegative on the diagonal and satisfies `0 < B (x - y) (x - y)` for distinct `x, y ∈ s`:
the sum `∑ₙ 2⁻ⁿ fₙ ⊗ fₙ` for a sequence of functionals `fₙ` in the unit ball of the dual that
separates the points of `s`. The function `x ↦ B (x - y) (x - y)` is then a smooth substitute, on
`s`, for the square of the distance to `y`, although the norm of `E` need not be differentiable.

## Main statements

* `Summable.exists_hasSum_smul`: the sum of an absolutely convergent series of rank-one
  operators.
* `TopologicalSpace.IsSeparable.exists_bilinear_sub_pos`: the existence of `B`.
-/

public section

open TopologicalSpace

/-- For a separable set `s` in a real normed space there is a continuous bilinear form `B`,
nonnegative on the diagonal, with `0 < B (x - y) (x - y)` for all distinct `x, y ∈ s`. -/
theorem TopologicalSpace.IsSeparable.exists_bilinear_sub_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (hs : IsSeparable s) :
    ∃ B : E →L[ℝ] E →L[ℝ] ℝ, (∀ x, 0 ≤ B x x) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 0 < B (x - y) (x - y) := by
  obtain ⟨f, hf, hinj⟩ := hs.exists_seq_dual_injOn (𝕜 := ℝ)
  -- The form is `∑ₙ 2⁻ⁿ fₙ ⊗ fₙ`.
  have hbound (n : ℕ) : ‖f n‖ * ‖(1 / 2 : ℝ) ^ n • f n‖ ≤ (1 / 2 : ℝ) ^ n := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) (hf n)).trans
      (mul_le_of_le_one_right (by positivity) (hf n))
  obtain ⟨B, hB⟩ := Summable.exists_hasSum_smul (f := f)
    (y := fun n ↦ (1 / 2 : ℝ) ^ n • f n)
    (summable_geometric_two.of_nonneg_of_le (fun n ↦ by positivity) hbound)
  have hsum (x : E) : HasSum (fun n ↦ (1 / 2 : ℝ) ^ n * (f n x * f n x)) (B x x) := by
    convert hasSum_apply (hB x) x using 2 with n
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hnn (x : E) (n : ℕ) : 0 ≤ (1 / 2 : ℝ) ^ n * (f n x * f n x) :=
    mul_nonneg (by positivity) (mul_self_nonneg _)
  refine ⟨B, fun x ↦ (hsum x).nonneg (hnn x), fun x hx y hy hxy ↦ ?_⟩
  -- Some functional of the sequence takes different values at `x` and `y`.
  obtain ⟨n, hn⟩ := Function.ne_iff.1 fun h ↦ hxy (hinj hx hy h)
  refine lt_of_lt_of_le ?_ (le_hasSum (hsum (x - y)) n fun m _ ↦ hnn _ m)
  rw [map_sub]
  exact mul_pos (by positivity) (mul_self_pos.2 (sub_ne_zero.2 hn))
