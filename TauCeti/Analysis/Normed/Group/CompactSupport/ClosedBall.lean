/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Compact support from vanishing outside a closed ball

On a proper seminormed group, a function vanishing wherever `r < ‖x‖` has compact support
(`HasCompactSupport.of_forall_lt_norm`). This is the form in which support bounds for functions
supported in a ball, such as solutions of the wave equation supported in a forward cone at a fixed
time, are usually stated.
-/

public section

open Metric

/-- On a proper seminormed group, a function vanishing outside the closed ball `{‖x‖ ≤ r}` has
compact support. -/
theorem HasCompactSupport.of_forall_lt_norm {E M : Type*} [SeminormedAddGroup E]
    [ProperSpace E] [Zero M] {f : E → M} {r : ℝ} (hf : ∀ x, r < ‖x‖ → f x = 0) :
    HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall 0 r) fun x hx ↦
    hf x (not_le.1 (mt mem_closedBall_zero_iff.2 hx))
