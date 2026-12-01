/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# The hat function

The hat (tent) function `φ t = max 0 (1 − |t|)` is the continuous piecewise linear function that
is `1` at the origin, vanishes outside `(-1, 1)` and is linear on `[-1, 0]` and on `[0, 1]`. Its
integer translates `t ↦ φ (t − k)` are the nodal basis of piecewise linear interpolation on the
integers.

## Main results

* `continuous_hatFunction`: the hat function is continuous.
* `hatFunction_eq_zero_iff`: it vanishes exactly when `1 ≤ |t|`.
* `hatFunction_of_mem_Icc`, `hatFunction_sub_one`: on `[0, 1]`, `φ t = 1 − t` and `φ (t − 1) = t`.
-/

public section

namespace TauCeti

/-- The hat function `φ t = max 0 (1 − |t|)`, supported in `[-1, 1]`. -/
noncomputable def hatFunction (t : ℝ) : ℝ := max 0 (1 - |t|)

/-- The defining formula of the hat function. -/
theorem hatFunction_def (t : ℝ) : hatFunction t = max 0 (1 - |t|) := by
  rw [hatFunction]

/-- The hat function is continuous. -/
@[fun_prop] theorem continuous_hatFunction : Continuous hatFunction := by
  unfold hatFunction
  fun_prop

/-- The hat function is nonnegative. -/
theorem hatFunction_nonneg (t : ℝ) : 0 ≤ hatFunction t :=
  le_max_left _ _

/-- The hat function is at most one. -/
theorem hatFunction_le_one (t : ℝ) : hatFunction t ≤ 1 := by
  rw [hatFunction]
  exact max_le zero_le_one (sub_le_self _ (abs_nonneg t))

/-- The hat function is even. -/
@[simp] theorem hatFunction_neg (t : ℝ) : hatFunction (-t) = hatFunction t := by
  rw [hatFunction, hatFunction, abs_neg]

/-- The hat function takes the value one at the origin. -/
@[simp] theorem hatFunction_zero : hatFunction 0 = 1 := by
  rw [hatFunction, abs_zero, sub_zero, max_eq_right zero_le_one]

/-- The hat function vanishes exactly outside `(-1, 1)`. -/
theorem hatFunction_eq_zero_iff {t : ℝ} : hatFunction t = 0 ↔ 1 ≤ |t| := by
  rw [hatFunction, max_eq_left_iff, sub_nonpos]

/-- On `[0, 1]`, the hat function is `1 − t`. -/
theorem hatFunction_of_mem_Icc {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : hatFunction t = 1 - t := by
  rw [hatFunction, abs_of_nonneg h0, max_eq_right (by linarith)]

/-- On `[0, 1]`, the hat function at `t − 1` is `t`. -/
theorem hatFunction_sub_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : hatFunction (t - 1) = t := by
  rw [hatFunction, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
  ring

end TauCeti
