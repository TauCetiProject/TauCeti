/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Normed.Operator.BackwardError

/-!
# Checks for the normwise backward error

We test `ContinuousLinearMap.isLeast_normwise_backwardError` on the identity of `ℝ`, show that
its hypothesis on a zero denominator is needed, compute the value `0` for `α = β = 0` and
`A y = b`, and compute the value for `y = 0`.
-/

namespace ContinuousLinearMap

/-- In `ℝ` with `A = 1`, `y = 1`, `b = 3` and `α = β = 1`, the backward error is `1`. -/
example : IsLeast {ε : ℝ | 0 ≤ ε ∧ ∃ (ΔA : ℝ →L[ℝ] ℝ) (Δb : ℝ), ‖ΔA‖ ≤ ε * 1 ∧ ‖Δb‖ ≤ ε * 1 ∧
    (ContinuousLinearMap.id ℝ ℝ + ΔA) 1 = 3 + Δb} 1 := by
  have h := isLeast_normwise_backwardError (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) (3 : ℝ)
    zero_le_one zero_le_one (fun h ↦ by norm_num at h)
  have hv : ‖(3 : ℝ) - ContinuousLinearMap.id ℝ ℝ 1‖ / (1 * ‖(1 : ℝ)‖ + 1) = 1 := by norm_num
  rwa [hv] at h

/-- With `α = β = 0` and `A y ≠ b`, no `ε` is admissible, so the hypothesis on a zero
denominator is needed. -/
example {𝕜 X Y : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (A : X →L[𝕜] Y) (y : X) (b : Y) (h : A y ≠ b) :
    {ε : ℝ | 0 ≤ ε ∧ ∃ (ΔA : X →L[𝕜] Y) (Δb : Y), ‖ΔA‖ ≤ ε * 0 ∧ ‖Δb‖ ≤ ε * 0 ∧
      (A + ΔA) y = b + Δb} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ε ⟨_, ΔA, Δb, hΔA, hΔb, he⟩ ↦ h ?_
  rw [mul_zero] at hΔA hΔb
  have hy : ΔA y = 0 := norm_le_zero_iff.1 <| (ΔA.le_opNorm y).trans <|
    (mul_le_mul_of_nonneg_right hΔA (norm_nonneg y)).trans_eq (zero_mul _)
  simpa [hy, norm_le_zero_iff.1 hΔb] using he

/-- With `α = β = 0` and `A y = b`, every `ε ≥ 0` is admissible and the backward error is `0`. -/
example {𝕜 X Y : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (A : X →L[𝕜] Y) (y : X) (b : Y) (h : A y = b) :
    IsLeast {ε : ℝ | 0 ≤ ε ∧ ∃ (ΔA : X →L[𝕜] Y) (Δb : Y), ‖ΔA‖ ≤ ε * 0 ∧ ‖Δb‖ ≤ ε * 0 ∧
      (A + ΔA) y = b + Δb} 0 := by
  have hl := isLeast_normwise_backwardError A y b le_rfl le_rfl fun _ ↦ h
  rwa [h, sub_self, norm_zero, zero_div] at hl

/-- With `y = 0` and `0 < β`, the perturbation of `A` has no effect and the backward error is
`‖b‖ / β`. -/
example {𝕜 X Y : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (A : X →L[𝕜] Y) (b : Y) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) :
    IsLeast {ε : ℝ | 0 ≤ ε ∧ ∃ (ΔA : X →L[𝕜] Y) (Δb : Y), ‖ΔA‖ ≤ ε * α ∧ ‖Δb‖ ≤ ε * β ∧
      (A + ΔA) 0 = b + Δb} (‖b‖ / β) := by
  have h := isLeast_normwise_backwardError A 0 b hα hβ.le
    (fun h ↦ absurd h (by simp [hβ.ne']))
  simpa using h

end ContinuousLinearMap
