/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Changes of time for successive stages of a deformation

A deformation run in `m` successive stages uses, for its `i`-th stage, the change of time
`TauCeti.stageTime m i t = Real.smoothTransition (m * t - i)`, a smooth function of `t` running
from `0` to `1` while `t` runs from `i / m` to `(i + 1) / m`. Composing the stages with these
changes of time keeps the whole deformation smooth jointly in the time and the point.

## Main declarations

* `TauCeti.stageTime m i`: the change of time of the `i`-th of `m` stages.
* `TauCeti.contDiff_stageTime`: it is smooth.
* `TauCeti.stageTime_mem_Icc`, `TauCeti.stageTime_zero`, `TauCeti.stageTime_one`: it takes values
  in `[0, 1]`, vanishes at time `0` and equals `1` at time `1` for `i < m`.
* `TauCeti.stageTime_eq_one_of_ne_zero`: a stage has finished once the next one has started.
-/

public section

noncomputable section

open Set

namespace TauCeti

/-- The change of time of the `i`-th of `m` successive stages of a deformation, a smooth
function running from `0` to `1` while `t` runs from `i / m` to `(i + 1) / m`. -/
def stageTime (m i : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (m * t - i)

/-- The defining formula of the change of time of a stage. -/
theorem stageTime_def (m i : ℕ) (t : ℝ) : stageTime m i t = Real.smoothTransition (m * t - i) :=
  (rfl)

theorem stageTime_mem_Icc (m i : ℕ) (t : ℝ) : stageTime m i t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem contDiff_stageTime {n : ℕ∞} (m i : ℕ) : ContDiff ℝ n (stageTime m i) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

@[simp]
theorem stageTime_zero (m i : ℕ) : stageTime m i 0 = 0 :=
  Real.smoothTransition.zero_of_nonpos (by simp)

theorem stageTime_one {m i : ℕ} (hi : i < m) : stageTime m i 1 = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
    linarith)

/-- A stage has finished once the next one has started. -/
theorem stageTime_eq_one_of_ne_zero {m i : ℕ} {t : ℝ} (h : stageTime m (i + 1) t ≠ 0) :
    stageTime m i t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  by_contra hlt
  exact h (Real.smoothTransition.zero_of_nonpos (by push_cast; linarith))

end TauCeti
