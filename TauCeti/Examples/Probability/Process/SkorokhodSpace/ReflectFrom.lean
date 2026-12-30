/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.ReflectFrom

/-!
# Examples: reflection from height `0`, and restarting at a zero of the reflected path

* For a path `y` with `y 0 = 0`, reflecting `y` from height `0` is reflecting it at its running
  infimum. The initial condition matters: for the constant path `1` the two reflections are the
  constants `1` and `0`.
* After a time `τ` at which a path `x` is at its running infimum, the reflected path of `x` is the
  reflected path of `x` restarted at `τ`: it starts afresh from `0`.
-/

public section

open TauCeti.Cadlag
open scoped NNReal

namespace TauCeti.Examples.CadlagReflectFrom

/-- Reflecting from height `0` a path started at `0` subtracts its running infimum. -/
example (y : Cadlag ℝ) (hy : y 0 = 0) (t : ℝ≥0) : reflectFrom 0 y t = y t - runningInf y t := by
  rw [reflectFrom_zero_left hy.le, reflected_apply]

/-- The constant path `1`, reflected from height `0`, is itself. -/
example : reflectFrom 0 (const 1) = const 1 := by
  ext t
  simp [reflectFrom_apply]

/-- The constant path `1`, reflected at its running infimum, is the zero path. -/
example : reflected (const 1) = const 0 := by
  simp

/-- After a time `τ` at which the path is at its running infimum, the reflected path is that of the
path restarted at `τ`. -/
example (x : Cadlag ℝ) (τ t : ℝ≥0) (hτ : reflected x τ = 0) :
    reflected x (τ + t) = reflected (restart τ x) t := by
  rw [reflected_add, hτ, reflectFrom_zero_left (by simp)]

end TauCeti.Examples.CadlagReflectFrom
