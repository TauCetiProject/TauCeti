/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Reflection

/-!
# Reflecting a càdlàg path from a height, and the reflected path after a time

For a real càdlàg path `y` and a height `z`, `TauCeti.Cadlag.reflectFrom z y` is the path `z + y`
reflected at `0`, that is, its Skorokhod reflection. Its value at `t` is
`z + y t - min 0 (z + inf_{s ≤ t} y s)` (`TauCeti.Cadlag.reflectFrom_apply`): it follows `z + y` as
long as this path is nonnegative, and is then pushed upwards just enough to stay nonnegative.

Write `I` for the running infimum of a real path `x`, and `restart τ x` for the path
`s ↦ x (τ + s) - x τ` of its increments after a time `τ` (`TauCeti.Cadlag.restart`). The infimum of
`x` over `[0, τ + t]` is the smaller of `I τ` and of `x τ` plus the running infimum at `t` of the
restarted path (`TauCeti.Cadlag.runningInf_add`). Hence, after any time `τ`, the reflected path
`x - I` is the restarted path reflected from the current height `x τ - I τ`:
`(x - I) (τ + t) = reflectFrom (x τ - I τ) (restart τ x) t` (`TauCeti.Cadlag.reflected_add`), for
every path and all times.

This is the pathwise part of the strong Markov property of `x - I` for a Lévy process `x`, which
combines it with the independence of the restarted path and the past at a stopping time. There the
time and the height are random, so one needs the joint measurability of `restart` in the time and
the path (`TauCeti.Cadlag.measurable_restart₂`), and that of `reflectFrom` in the height and the
path, proved here (`TauCeti.Cadlag.measurable_reflectFrom₂`).

## Main declarations

* `TauCeti.Cadlag.reflectFrom`: the path `z + y` reflected at `0`.
* `TauCeti.Cadlag.reflected_add`: the reflected path after a time.
* `TauCeti.Cadlag.reflectFrom_zero_left`: reflecting from height `0` a path that starts at or below
  `0` is reflecting it at its running infimum.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281, 2002, §1.1.2, p. 20.
* J. Bertoin, *Lévy Processes*, Cambridge University Press, 1996, Proposition VI.1 (for the dual
  process `-X`).
-/

public section

open scoped NNReal

namespace TauCeti.Cadlag

section Reflection

variable (x y : Cadlag ℝ) (z : ℝ) (τ t : ℝ≥0)

/-- The path `z + y` **reflected at `0`**, for a height `z` and a path `y`: the Skorokhod reflection
of `z + y`. Its value at `t` is `z + y t - min 0 (z + inf_{s ≤ t} y s)`
(`TauCeti.Cadlag.reflectFrom_apply`). -/
noncomputable def reflectFrom (z : ℝ) (y : Cadlag ℝ) : Cadlag ℝ :=
  (map (z + ·) y).skorokhodReflection

/-- The path `reflectFrom z y` is the Skorokhod reflection at `0` of the path `z + y`. -/
theorem reflectFrom_def : reflectFrom z y = (map (z + ·) y).skorokhodReflection := (rfl)

/-- The value at `t` of the path `z + y` reflected at `0`. -/
theorem reflectFrom_apply : reflectFrom z y t = z + y t - min 0 (z + runningInf y t) := by
  have hreg : (map (z + ·) y).skorokhodRegulator t = -min 0 (z + runningInf y t) := by
    rw [skorokhodRegulator_eq_negPart_runningInf, runningInf_map_const_add,
      negPart_eq_neg_inf_zero, inf_comm]
  rw [reflectFrom_def, skorokhodReflection_apply, hreg, map_apply y (continuous_const_add z),
    ← sub_eq_add_neg]

/-- A path reflected from any height is nonnegative. -/
theorem reflectFrom_nonneg : 0 ≤ reflectFrom z y t := by
  rw [reflectFrom_def]
  exact skorokhodReflection_nonneg _ t

/-- The path `y` reflected from the height `z` starts at the positive part of `z + y 0`; in
particular it starts at `z` when `0 ≤ z` and `y 0 = 0`. -/
@[simp] theorem reflectFrom_apply_zero : reflectFrom z y 0 = (z + y 0)⁺ := by
  rw [reflectFrom_def, skorokhodReflection_zero, map_apply_zero]

variable {y} in
/-- Reflecting from height `0` a path that starts at or below `0` is reflecting it at its running
infimum. This fails for paths starting above `0`: for `y` constant equal to `1`, the two paths are
constant equal to `1` and `0`. -/
theorem reflectFrom_zero_left (h : y 0 ≤ 0) : reflectFrom 0 y = reflected y := by
  ext t
  rw [reflectFrom_apply, reflected_apply, zero_add, zero_add,
    min_eq_right ((y.runningInf_le zero_le).trans h)]

/-- **The reflected path after a time**: after `τ`, the path reflected at its running infimum is the
restarted path reflected from the current height `reflected x τ`. -/
theorem reflected_add : reflected x (τ + t) = reflectFrom (reflected x τ) (restart τ x) t := by
  have hmin : runningInf x (τ + t) - runningInf x τ =
      min 0 (reflected x τ + runningInf (restart τ x) t) := by
    rw [runningInf_add, ← min_sub_sub_right, sub_self, reflected_apply, sub_add_eq_add_sub]
  rw [reflectFrom_apply, ← hmin, restart_apply, reflected_apply, reflected_apply]
  ring

end Reflection

section Measurability

/-- The path `reflectFrom z y` is jointly Borel measurable in the height `z` and the path `y`. -/
theorem measurable_reflectFrom₂ : Measurable fun p : ℝ × Cadlag ℝ ↦ reflectFrom p.1 p.2 := by
  refine measurable_iff_eval.2 fun t ↦ ?_
  simp only [reflectFrom_apply]
  exact (measurable_fst.add ((measurable_eval t).comp measurable_snd)).sub
    (measurable_const.min (measurable_fst.add
      ((measurable_runningInf_apply t).comp measurable_snd)))

end Measurability

end TauCeti.Cadlag
