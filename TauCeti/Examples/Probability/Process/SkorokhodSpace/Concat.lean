/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.Process.SkorokhodSpace.FiniteDimensional
public import TauCeti.Probability.Process.SkorokhodSpace.Concat
import TauCeti.Probability.Process.SkorokhodSpace.Evaluation

/-!
# Checks: shift, stopping and concatenation of càdlàg paths

These examples check the statements of `TauCeti.Probability.Process.SkorokhodSpace.Concat` on
explicit paths:

* concatenating at time `0` gives the second path, stopping is idempotent, and continuing a path by
  the constant path at its value at `s` stops it at `s`;
* the paths `1_{[1 + 1 / (n + 1), ∞)}` converge to `1_{[1, ∞)}`, but their shifts by `1` do not
  converge to the shift of the limit, which is the constant path at `1`;
* neither the shift by `1` nor stopping at `1` is continuous at `1_{[1, ∞)}`;
* concatenation at `1` is continuous at `(1_{[1, ∞)}, 1)`, where the second path starts from the
  value of the first one at `1`, but not at `(1_{[1, ∞)}, 0)`;
* concatenation at any time `s` is continuous at `(x, shift s x)`, for every path `x`.
-/

open Filter TauCeti.Cadlag TauCeti.Examples.SkorokhodFiniteDimensional
open scoped NNReal Topology

public section

namespace TauCeti.Examples.SkorokhodConcat

section Defs

variable {E : Type*} [TopologicalSpace E]

example (x y : Cadlag E) : concat 0 x y = y := by simp

example (s : ℝ≥0) (x : Cadlag E) : stop s (stop s x) = stop s x := by simp

example (s : ℝ≥0) (x : Cadlag E) : concat s x (const (x s)) = stop s x := concat_const_eq_stop s x

end Defs

/-- The path `1_{[a, ∞)}` shifted by `a` is the constant path at `1`. -/
theorem shift_unitStep_self (a : ℝ≥0) : shift a (unitStep a) = const 1 := by
  ext t
  simp [unitStep_apply]

-- The paths `1_{[1 + 1 / (n + 1), ∞)}` converge to `1_{[1, ∞)}`, but their shifts by `1` do not
-- converge to the shift of the limit: they all start from `0`.
example : Tendsto (fun n : ℕ ↦ unitStep (1 + 1 / ((n : ℝ≥0) + 1))) atTop (𝓝 (unitStep 1)) ∧
    shift 1 (unitStep 1) = const 1 ∧
    ¬Tendsto (fun n : ℕ ↦ shift 1 (unitStep (1 + 1 / ((n : ℝ≥0) + 1)))) atTop (𝓝 (const 1)) := by
  refine ⟨tendsto_unitStep one_pos, shift_unitStep_self 1, fun h ↦ ?_⟩
  have h₀ := (continuous_eval_zero (E := ℝ)).continuousAt.tendsto.comp h
  have hzero (n : ℕ) : shift 1 (unitStep (1 + 1 / ((n : ℝ≥0) + 1))) 0 = 0 := by
    simp [unitStep_apply]
  simp only [Function.comp_def, hzero, const_apply, tendsto_const_nhds_iff] at h₀
  exact zero_ne_one h₀

-- The shift by `1` and stopping at `1` are not continuous at `1_{[1, ∞)}`.
example : ¬ContinuousAt (shift 1) (unitStep 1) ∧ ¬ContinuousAt (stop 1) (unitStep 1) := by
  simp [not_continuousAt_unitStep]

-- Concatenation at `1` is continuous at `(1_{[1, ∞)}, 1)`, although `1_{[1, ∞)}` jumps at `1`.
example : ContinuousAt (fun p : Cadlag ℝ × Cadlag ℝ ↦ concat 1 p.1 p.2) (unitStep 1, const 1) := by
  simp [unitStep_apply]

-- It is not continuous at `(1_{[1, ∞)}, 0)`: the second path does not start from the value `1`.
example :
    ¬ContinuousAt (fun p : Cadlag ℝ × Cadlag ℝ ↦ concat 1 p.1 p.2) (unitStep 1, const 0) := by
  simp [unitStep_apply, not_continuousAt_unitStep]

-- For every path `x` and every time `s`, concatenation at `s` is continuous at `(x, shift s x)`.
example {E : Type*} [PseudoEMetricSpace E] (s : ℝ≥0) (x : Cadlag E) :
    ContinuousAt (fun p : Cadlag E × Cadlag E ↦ concat s p.1 p.2) (x, shift s x) :=
  continuousAt_concat_iff.2 (.inr (.of_eq (by simp)))

end TauCeti.Examples.SkorokhodConcat
