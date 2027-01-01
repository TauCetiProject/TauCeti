/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianSnake.Run
public import TauCeti.Topology.ContinuousMap.Polish
public import TauCeti.Topology.PathSpace.Moore.Metric
public import TauCeti.Topology.PathSpace.Moore.Truncate

/-!
# Examples: continuous explorations by Moore paths

Real runs form a Polish space. The run constantly equal to a path of length one is coherent and its
lifetime never vanishes, yet its duration is `0`: in `ℝ≥0`, the supremum of the unbounded set of
times of positive lifetime is `0`. Minimal lifetimes and frozen runs vary continuously, and `simp`
computes the minimal lifetime of a shifted run. Truncating a fixed path `w` at a continuously
varying length `f s` gives a coherent run, with lifetime `min (f s) w.length` at time `s`.
-/

public section

open TauCeti TauCeti.BrownianSnake
open scoped NNReal

namespace TauCeti.Examples.BrownianSnakeRun

/-- Real runs form a Polish space. -/
example : PolishSpace (Run ℝ) :=
  inferInstance

/-- The minimal lifetime between two exploration times is jointly continuous in the run and both
times. -/
example {X : Type*} [TopologicalSpace X] :
    Continuous fun p : Run X × ℝ≥0 × ℝ≥0 ↦ p.1.life.uIccInf p.2.1 p.2.2 := by
  fun_prop

/-- The minimal lifetime of a shifted run is the minimal lifetime between the shifted times. -/
example {X : Type*} [TopologicalSpace X] (W : Run X) (s a b : ℝ≥0) :
    (W.shift s).life.uIccInf a b = W.life.uIccInf (s + a) (s + b) := by
  simp

/-- Freezing a run at a time is jointly continuous in the run and the time. -/
example {X : Type*} [TopologicalSpace X] :
    Continuous fun p : Run X × ℝ≥0 ↦ stopAt p.2 p.1 := by
  fun_prop

/-- The run constantly equal to a path of length one is coherent and its lifetime never vanishes:
its first zero is `∞`. -/
example : Run.Coherent (.const ℝ≥0 (MoorePath.constOfLength (0 : ℝ) 1)) ∧
    Run.firstZero (.const ℝ≥0 (MoorePath.constOfLength (0 : ℝ) 1)) = ⊤ :=
  ⟨Run.coherent_const _, Run.firstZero_eq_top_iff.2 fun _ ↦ by simp⟩

/-- The duration of the run constantly equal to a path of length one is `0`, although its lifetime
never returns to `0`. -/
example : Run.duration (.const ℝ≥0 (MoorePath.constOfLength (0 : ℝ) 1)) = 0 := by
  refine Run.duration_eq_zero_of_not_bddAbove fun ⟨b, hb⟩ ↦ ?_
  exact (lt_add_one b).not_ge (hb (by simp))

/-- Truncating a path `w` at a continuously varying length `f s` gives a coherent run. -/
example {X : Type*} [TopologicalSpace X] (w : MoorePath X) (f : C(ℝ≥0, ℝ≥0)) :
    Run.Coherent (⟨fun s ↦ w.truncate (f s), by fun_prop⟩ : Run X) := by
  refine Run.coherent_def.2 fun s t u hu ↦ ?_
  have hs := hu.trans (ContinuousMap.uIccInf_le_left _ s t)
  have ht := hu.trans (ContinuousMap.uIccInf_le_right _ s t)
  simp only [Run.life_apply, ContinuousMap.coe_mk, MoorePath.length_truncate, le_min_iff] at hs ht
  simp [min_eq_left hs.1, min_eq_left ht.1]

/-- The lifetime of the run obtained by truncating a path `w` at `f s` is `min (f s) w.length`. -/
example {X : Type*} [TopologicalSpace X] (w : MoorePath X) (f : C(ℝ≥0, ℝ≥0)) (s : ℝ≥0) :
    Run.life (⟨fun s ↦ w.truncate (f s), by fun_prop⟩ : Run X) s = min (f s) w.length := by
  simp

end TauCeti.Examples.BrownianSnakeRun
