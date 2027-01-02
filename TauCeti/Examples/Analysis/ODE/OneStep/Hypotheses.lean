/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.OneStep.Convergence

/-!
# The hypotheses of the stability and convergence theorems for one-step methods are needed

Each theorem below shows that one hypothesis of a theorem on one-step methods cannot be dropped:
there is an example on `ℝ` that satisfies the other hypotheses and for which the conclusion fails.

* The stability theorems assume nonnegative steps. There is an increment that is `1`-Lipschitz in
  the state and for which the stability bound fails after the steps `1, -1`
  (`TauCeti.Examples.OneStep.exists_exp_mul_lt_norm_oneStepSeq_sub_of_neg_step`). The increment used
  in the proof is `Φ t u s = u` for `s ≥ 0` and `-u` for `s < 0`: the two steps lead back to the
  first node, but they multiply the distance of two numerical solutions by `4`.
* They also assume that the increment is Lipschitz in the state. For the continuous increment
  `Φ t u s = √|u|`, no constant bounds the distance after one step of size `1` by a multiple of the
  distance of the initial values
  (`TauCeti.Examples.OneStep.exists_mul_lt_norm_oneStepSeq_sub_sqrt`).
* The convergence theorem on uniform meshes assumes a defect `O(s ^ (p + 1))` with `p ≠ 0`. The
  method with increment `0` has the defect `s` along `y t = t`, and it does not converge to `y`
  (`TauCeti.Examples.OneStep.not_exists_forall_norm_sub_oneStepSeq_zero_le`).
* The bound of the convergence theorem for a mesh with variable steps uses an upper bound of all
  steps. If the first step has length `1` and the others have length `η`, then the error can exceed
  the bound for `hmax = η` (`TauCeti.Examples.OneStep.gronwallBound_lt_norm_sub_oneStepSeq`).
-/

public section

open scoped NNReal

namespace TauCeti.Examples.OneStep

/-- **Nonnegative steps are needed for stability.** There are an increment function that is
`1`-Lipschitz in the state and a mesh `h` with the first two steps `1` and `-1` for which the bound
`exp (L (t_n - t₀)) ‖y₀ - y₀'‖` of `TauCeti.norm_oneStepSeq_sub_oneStepSeq_le` fails at `n = 2`. -/
theorem exists_exp_mul_lt_norm_oneStepSeq_sub_of_neg_step :
    ∃ (Φ : ℝ → ℝ → ℝ → ℝ) (h : ℕ → ℝ), h 0 = 1 ∧ h 1 = -1 ∧
      (∀ t s, LipschitzWith 1 fun u ↦ Φ t u s) ∧
      Real.exp ((1 : ℝ≥0) * (meshNode 0 h 2 - 0)) * ‖(1 : ℝ) - 0‖ <
        ‖oneStepSeq Φ 0 h 1 2 - oneStepSeq Φ 0 h 0 2‖ := by
  refine ⟨fun _ u s ↦ if 0 ≤ s then u else -u, fun n ↦ if n = 0 then 1 else -1, by simp, by simp,
    fun _ s ↦ ?_, ?_⟩
  · dsimp only
    split_ifs
    exacts [LipschitzWith.id, LipschitzWith.id.neg]
  · norm_num [meshNode_succ, oneStepSeq_succ]

/-- **The Lipschitz condition is needed for stability.** For the continuous increment function
`Φ t u s = √|u|` and one step of size `1`, the distance of the numerical solutions from `y₀` and
from `0` is not bounded by a multiple of `‖y₀ - 0‖`. -/
theorem exists_mul_lt_norm_oneStepSeq_sub_sqrt (C : ℝ) :
    ∃ y₀ : ℝ, C * ‖y₀ - 0‖ < ‖oneStepSeq (fun _ u _ ↦ √|u|) 0 (fun _ ↦ 1) y₀ 1 -
      oneStepSeq (fun _ u _ ↦ √|u|) 0 (fun _ ↦ 1) 0 1‖ := by
  have hC : 0 < |C| + 1 := by positivity
  set δ := (|C| + 1)⁻¹ with hδ
  have hδ0 : 0 < δ := inv_pos.2 hC
  refine ⟨δ ^ 2, ?_⟩
  have hCδ : C * δ < 1 := by
    rw [hδ, ← div_eq_mul_inv, div_lt_one hC]
    linarith [le_abs_self C]
  have hY : (0 : ℝ) ≤ δ ^ 2 + δ := by positivity
  simp only [oneStepSeq_succ, oneStepSeq_zero, abs_zero, Real.sqrt_zero, smul_eq_mul, one_mul,
    add_zero, sub_zero, abs_of_nonneg (sq_nonneg δ), Real.sqrt_sq hδ0.le, Real.norm_eq_abs,
    abs_of_nonneg hY]
  nlinarith

/-- **A defect `O(s)` is not enough for convergence.** The method with increment function `0`, which
is `0`-Lipschitz in the state, has the defect `s` along `y t = t`. So the hypotheses of
`TauCeti.exists_forall_norm_sub_oneStepSeq_uniform_le` other than `p ≠ 0` hold on `[0, 1]` with
`p = 0` and `C = 1`. But the errors at the nodes are not at most `1 / 2` for all large numbers `N`
of steps, since for `N ≥ 1` the error at the last node is `1`. -/
theorem not_exists_forall_norm_sub_oneStepSeq_zero_le :
    (∀ t s : ℝ, 0 ≤ s → ‖oneStepDefect 0 (fun r : ℝ ↦ r) t s‖ ≤ 1 * s ^ (0 + 1)) ∧
      ¬∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n ≤ N,
        ‖(n * (1 / N) : ℝ) - oneStepSeq 0 0 (fun _ ↦ 1 / N) 0 n‖ ≤ 1 / 2 := by
  refine ⟨fun t s hs ↦ by simp [abs_of_nonneg hs], fun ⟨N₀, H⟩ ↦ ?_⟩
  have hN : ((N₀ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have := H (N₀ + 1) (Nat.le_succ _) _ le_rfl
  rw [oneStepSeq_eq_add_sum, mul_one_div_cancel hN] at this
  norm_num at this

/-- **The error bound needs a bound of all steps.** The method with increment function
`Φ t u s = t`, which is `0`-Lipschitz in the state, has the defect `s ^ 2 / 2` along
`y t = t ^ 2 / 2`. On the mesh from `0` with first step `1` and all other steps `η < 1`, its error
after the first step is `1 / 2`. This is more than the bound of `TauCeti.norm_sub_oneStepSeq_le`
with `p = 1`, `C = 1 / 2` and `hmax = η`, which is `η / 2`. -/
theorem gronwallBound_lt_norm_sub_oneStepSeq {η : ℝ} (hη : η < 1) :
    (∀ t s : ℝ, ‖oneStepDefect (fun r _ _ ↦ r) (fun r : ℝ ↦ r ^ 2 / 2) t s‖ ≤
        1 / 2 * s ^ (1 + 1)) ∧
      gronwallBound ‖(0 : ℝ) ^ 2 / 2 - 0‖ (0 : ℝ≥0) (1 / 2 * η ^ 1)
          (meshNode 0 (fun n ↦ if n = 0 then 1 else η) 1 - 0) <
        ‖meshNode 0 (fun n ↦ if n = 0 then 1 else η) 1 ^ 2 / 2 -
          oneStepSeq (fun r _ _ ↦ r) 0 (fun n ↦ if n = 0 then 1 else η) (0 : ℝ) 1‖ := by
  refine ⟨fun t s ↦ ?_, ?_⟩
  · rw [oneStepDefect_def, smul_eq_mul,
      show (t + s) ^ 2 / 2 - t ^ 2 / 2 - s * t = 1 / 2 * s ^ (1 + 1) by ring,
      Real.norm_of_nonneg (by rw [one_add_one_eq_two]; positivity)]
  · norm_num [meshNode_succ, oneStepSeq_succ, gronwallBound_K0]
    linarith

end TauCeti.Examples.OneStep
