/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Adaptive.HeunEuler
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Example: the Heun–Euler indicator bound is sharp

For the field `f t u = u` on a real normed space, `f (t + h)` is `1`-Lipschitz and does not depend
on the time, so `TauCeti.norm_heunEulerPair_highOutput_sub_lowOutput_le` applies with `M = 0` and
`K = 1` and bounds the difference of the two outputs of the Heun–Euler pair by `‖u‖ h² / 2`. The
difference is `(h² / 2) • u`, so the bound is an equality.

For `y' = sin y` the field is `1`-Lipschitz, does not depend on the time and is bounded by `1`, so
`TauCeti.heunEulerRun_completion_of_lipschitzOnWith` applies on the whole line with `M = 0`,
`K = 1` and `Cf = 1` at every state, whatever states the run reaches: the Heun method controlled
by the clipped I-controller on the indicator `‖Δ‖ / tol` reaches every final time `T ≥ 0`.
-/

public section

namespace TauCeti.Examples.HeunEulerIndicator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `f t u = u`, the difference of the two outputs of the Heun–Euler pair has norm exactly
`‖u‖ h² / 2`. This is the bound `TauCeti.norm_heunEulerPair_highOutput_sub_lowOutput_le` with the
time modulus `M = 0` and the Lipschitz constant `K = 1`, so that bound is attained for every step
`h ≥ 0`. -/
theorem norm_highOutput_sub_lowOutput (t : ℝ) (u : E) (h : ℝ) :
    ‖heunEulerPair.highOutput (fun _ v ↦ v) t u h - heunEulerPair.lowOutput (fun _ v ↦ v) t u h‖ =
      ‖u‖ * h ^ 2 / 2 := by
  rw [norm_heunEulerPair_highOutput_sub_lowOutput, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, ← sq_abs h]
  ring

/-- For `y' = sin y`, the Heun method started at time `0` from any state `u₀`, controlled by the
clipped I-controller with safety factor `1` and growth factors in `[1 / 2, 2]` on the indicator
`‖Δ‖ / tol` of the Heun–Euler pair, with rejection factor `1 / 2` and the step cap and first
proposal `H > 0`, reaches every final time `T ≥ 0`. -/
theorem exists_sin_adaptiveRun_time_eq {tol H T : ℝ} (htol : 0 < tol) (hH : 0 < H) (hT : 0 ≤ T)
    (u₀ : ℝ) :
    ∃ N, (adaptiveRun (ButcherTableau.heun.increment fun _ ↦ Real.sin)
      (fun t u h ↦ ‖heunEulerPair.highOutput (fun _ ↦ Real.sin) t u h -
        heunEulerPair.lowOutput (fun _ ↦ Real.sin) t u h‖ / tol)
      (indicatorProposal (fun t u h ↦ ‖heunEulerPair.highOutput (fun _ ↦ Real.sin) t u h -
        heunEulerPair.lowOutput (fun _ ↦ Real.sin) t u h‖ / tol) 1 (1 / 2) 2 2)
      (1 / 2) T H ⟨0, u₀, H⟩ N).time = T :=
  ⟨_, heunEulerRun_completion_of_lipschitzOnWith (K := fun _ ↦ 1) (S := fun _ ↦ Set.univ)
    (M := 0) (c := 1 / tol) (Cf := 1) (by norm_num) (by norm_num) one_pos (by norm_num)
    (by norm_num) (by positivity) one_pos hT hH le_rfl
    (fun _ _ _ _ _ ↦ by positivity) (fun _ _ _ _ _ ↦ by rw [one_div_mul_eq_div])
    (fun _ _ _ _ _ ↦ Real.lipschitzWith_sin.lipschitzOnWith) (fun _ _ ↦ Set.mem_univ _)
    (fun _ _ _ _ _ ↦ Set.mem_univ _) (fun _ _ _ _ _ ↦ by simp)
    (fun _ _ ↦ by simpa using Real.abs_sin_le_one _) le_rfl⟩

end TauCeti.Examples.HeunEulerIndicator
