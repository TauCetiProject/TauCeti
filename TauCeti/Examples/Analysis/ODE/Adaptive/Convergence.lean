/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Adaptive.Completion
public import TauCeti.Analysis.ODE.Adaptive.Convergence
public import TauCeti.Analysis.ODE.Adaptive.Reliability
public import TauCeti.Analysis.ODE.RungeKutta.Embedded
public import TauCeti.Analysis.ODE.RungeKutta.ExplicitEuler
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Checks for the convergence of adaptive runs

These examples use the clipped I-controller `TauCeti.indicatorProposal` with the difference of the
two outputs of the Heun–Euler pair, divided by a tolerance, as indicator. The rejection factor is
`1 / 2`, the safety factor is `1` and the growth factors lie in `[1 / 2, 2]`.

* For `y' = t` on `[0, 1]` the indicator of a step `h` is `h ^ 2 / (2 tol)`. The run with the Euler
  update and the step cap `H` reaches the time `1`, and if `H → 0` its final state tends to
  `y 1 = 1 / 2`, whatever the tolerances are. This combines the completion theorem
  `TauCeti.indicatorRun_completion`, whose constants depend on the tolerance, with
  `TauCeti.tendsto_adaptiveRun_value`.
* The step cap is needed: for `y' = t (1 - t)`, `y 0 = 0` and the step `1` from the time `0`, both
  outputs of the pair are `0`, so the step is accepted for every tolerance, and the final error is
  `1 / 6`.
* The convergence of the initial states is needed: for `y' = 0`, `y = 0` and the initial state `1`
  the error is `1` at every accepted time of every run.
-/

public section

namespace TauCeti.Examples.AdaptiveConvergence

open Filter Set Topology
open scoped NNReal

/-- The difference of the outputs of the Heun–Euler pair for the field `f`, divided by the
tolerance `tol`. -/
noncomputable def heunEulerIndicator (f : ℝ → ℝ → ℝ) (tol t u h : ℝ) : ℝ :=
  ‖embeddedIndicator (heunEulerPair.lowOutput f t u h) (heunEulerPair.highOutput f t u h)‖ / tol

/-- The run for the field `f` on `[0, 1]` with increment `Φ`, tolerance `tol`, step cap and first
proposal `H`, and the initial state `u₀`. -/
noncomputable def controlledRun (Φ : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (tol H u₀ : ℝ) :
    ℕ → AdaptiveState ℝ :=
  adaptiveRun Φ (heunEulerIndicator f tol)
    (indicatorProposal (heunEulerIndicator f tol) 1 (1 / 2) 2 2) (1 / 2) 1 H ⟨0, u₀, H⟩

/-- The indicator is half the step times the change of the field over the Euler step, divided by the
tolerance. -/
theorem heunEulerIndicator_eq (f : ℝ → ℝ → ℝ) (tol t u h : ℝ) :
    heunEulerIndicator f tol t u h = |h / 2 * (f (t + h) (u + h * f t u) - f t u)| / tol := by
  rw [heunEulerIndicator, embeddedIndicator_def, heunEulerPair_highOutput_sub_lowOutput]
  simp [abs_mul, abs_div]

/-! ### Euler steps for `y' = t` with a vanishing step cap -/

/-- For `y' = t`, every run with positive tolerance and step cap reaches the time `1`. -/
theorem exists_time_controlledRun_eq_one {tol H : ℝ} (htol : 0 < tol) (hH : 0 < H) (u₀ : ℝ)
    (Φ : ℝ → ℝ → ℝ → ℝ) : ∃ N, (controlledRun Φ (fun t _ ↦ t) tol H u₀ N).time = 1 := by
  have hw (t u h : ℝ) : heunEulerIndicator (fun t _ ↦ t) tol t u h = 1 / (2 * tol) * h ^ 2 := by
    rw [heunEulerIndicator_eq, add_sub_cancel_left, abs_of_nonneg (by nlinarith [sq_nonneg h])]
    field_simp
  exact ⟨_, indicatorRun_completion (r := 2) (Cw := 1 / (2 * tol)) (by norm_num) (by norm_num)
    one_pos (by norm_num) (by norm_num) (by norm_num) two_ne_zero (by positivity) zero_le_one hH
    le_rfl (fun n h _ _ _ ↦ by rw [hw]; positivity) (fun n h _ _ _ ↦ (hw _ _ _).le) le_rfl⟩

/-- For `y' = t`, `y 0 = 0`, Euler steps controlled by the Heun–Euler indicator reach the time `1`
at states that tend to `y 1 = 1 / 2` when the step caps tend to `0`. The tolerances are arbitrary
positive numbers. -/
theorem exists_tendsto_controlledRun_value {ι : Type*} {l : Filter ι} {tol H : ι → ℝ}
    (htol : ∀ i, 0 < tol i) (hH : ∀ i, 0 < H i) (hH₀ : Tendsto H l (𝓝 0)) :
    ∃ N : ι → ℕ,
      (∀ i, (controlledRun (explicitEuler.increment fun t _ ↦ t) (fun t _ ↦ t)
        (tol i) (H i) 0 (N i)).time = 1) ∧
      Tendsto (fun i ↦ (controlledRun (explicitEuler.increment fun t _ ↦ t)
        (fun t _ ↦ t) (tol i) (H i) 0 (N i)).value) l (𝓝 (1 / 2)) := by
  choose N hN using fun i ↦ exists_time_controlledRun_eq_one (htol i) (hH i) 0
    (explicitEuler.increment fun t _ ↦ t)
  refine ⟨N, hN, ?_⟩
  have hy : IsIntegralCurveOn (fun t : ℝ ↦ t ^ 2 / 2) (fun t _ ↦ t) (Icc 0 1) := fun t _ ↦ by
    simpa using ((hasDerivAt_pow 2 t).div_const 2).hasDerivWithinAt
  have h := tendsto_adaptiveRun_value (y := fun t ↦ t ^ 2 / 2) (a := 0) (T := 1) (L := 0) (h₀ := 1)
    (H := H) (s₀ := fun i ↦ ⟨0, 0, H i⟩) (N := N)
    (θ := fun _ ↦ 1 / 2) (w := fun i ↦ heunEulerIndicator (fun t _ ↦ t) (tol i))
    one_pos (fun t h _ _ _ _ ↦ by simp)
    (fun τ hτ ↦ exists_forall_norm_oneStepDefect_le_of_pow (p := 1) (C := (1 : ℝ≥0) / 2)
      one_ne_zero one_pos (fun t h ht hh _ hth ↦ explicitEuler_defect_le hy
        (LipschitzWith.id.lipschitzOnWith) ⟨ht, by linarith⟩ ⟨by linarith, hth⟩) hτ)
    (.of_forall fun _ ↦ by norm_num)
    (.of_forall fun i t u h hh ↦
      indicatorProposal_nonneg _ _ _ t u hh (by norm_num) (by norm_num))
    (.of_forall fun i ↦ ⟨(hH i).le, le_rfl⟩) (.of_forall fun _ ↦ rfl)
    (by simpa using tendsto_const_nhds) hH₀ (.of_forall hN)
  rwa [one_pow] at h

/-! ### The step cap is needed -/

/-- For `y' = t (1 - t)`, the step `1` from the time `0` has indicator `0` for every tolerance, so
the run with the Heun update and the constant step cap `1` is at the time `1` with the state `0`
after its first step and stays there. -/
theorem controlledRun_eq (tol : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (controlledRun (ButcherTableau.heun.increment fun t _ ↦ t * (1 - t)) (fun t _ ↦ t * (1 - t))
      tol 1 0 n).time = 1 ∧
    (controlledRun (ButcherTableau.heun.increment fun t _ ↦ t * (1 - t)) (fun t _ ↦ t * (1 - t))
      tol 1 0 n).value = 0 := by
  have hstep : acceptedStep (heunEulerIndicator (fun t _ ↦ t * (1 - t)) tol) (1 / 2) 1
      ⟨0, 0, 1⟩ = 1 := by
    rw [acceptedStep_eq_of_firstAccepted (k := 0)]
    · simp [AdaptiveState.firstTrial_def]
    · simp [firstAccepted_iff_isLeast, heunEulerIndicator_eq, AdaptiveState.firstTrial_def,
        IsLeast, mem_lowerBounds]
  have h₁ : (controlledRun (ButcherTableau.heun.increment fun t _ ↦ t * (1 - t))
      (fun t _ ↦ t * (1 - t)) tol 1 0 1).time = 1 ∧
      (controlledRun (ButcherTableau.heun.increment fun t _ ↦ t * (1 - t))
      (fun t _ ↦ t * (1 - t)) tol 1 0 1).value = 0 := by
    rw [controlledRun, adaptiveRun_succ, adaptiveRun_zero, adaptiveTransition_of_lt (by simp),
      hstep]
    simp
  rwa [controlledRun, adaptiveRun_eq_of_le_time (n := 1) (T := 1) h₁.1.ge (by lia)]

/-- For `y' = t (1 - t)`, `y 0 = 0` and the constant step cap `1`, the error at the final time is
`1 / 6` for every tolerance. The indicator of the step `1` is `0`, see the proof of
`TauCeti.Examples.AdaptiveConvergence.controlledRun_eq`. So a step cap that tends to `0` with the
tolerance cannot be dropped from `TauCeti.tendsto_adaptiveRun_value`. -/
theorem norm_sub_controlledRun_value (tol : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ‖(1 / 2 - 1 / 3 : ℝ) - (controlledRun (ButcherTableau.heun.increment fun t _ ↦ t * (1 - t))
      (fun t _ ↦ t * (1 - t)) tol 1 0 n).value‖ = 1 / 6 := by
  rw [(controlledRun_eq tol hn).2]
  norm_num

/-- The solution of `y' = t (1 - t)`, `y 0 = 0`, whose value at `1` is `1 / 2 - 1 / 3`. -/
theorem isIntegralCurve_mul_one_sub :
    IsIntegralCurve (fun t : ℝ ↦ t ^ 2 / 2 - t ^ 3 / 3) fun t _ ↦ t * (1 - t) := fun t ↦ by
  convert ((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_pow 3 t).div_const 3) using 1
  norm_num
  ring

/-! ### The convergence of the initial states is needed -/

/-- For `y' = 0` the state never changes: against the solution `y = 0`, a run from the state `1` has
error `1` at every accepted time, whatever its tolerance and its step cap are. -/
theorem norm_controlledRun_value (tol H : ℝ) (n : ℕ) :
    ‖(controlledRun (explicitEuler.increment 0) 0 tol H 1 n).value‖ = 1 := by
  suffices h : (controlledRun (explicitEuler.increment 0) 0 tol H 1 n).value = 1 by
    simp [h]
  induction n with
  | zero => simp [controlledRun]
  | succ n ih =>
    rw [controlledRun] at ih ⊢
    rw [adaptiveRun_succ, value_adaptiveTransition, ih]
    simp

end TauCeti.Examples.AdaptiveConvergence
