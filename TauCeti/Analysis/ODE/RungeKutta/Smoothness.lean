/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.ODE.RungeKutta.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smoothness of explicit Runge–Kutta methods

One step of an explicit Runge–Kutta method evaluates the field finitely many times, so its stages
and its increment function are as smooth in `(t, y, h)` as the field is in `(t, y)`, for all steps
`h`. For an implicit tableau the stage vector is a smooth function of the step only near `h = 0`,
by the implicit function theorem; see `TauCeti.ButcherTableau.exists_stageBranch`.

## Main results

* `TauCeti.ButcherTableau.contDiff_stageMap`: if the field is `C^n` in `(t, y)` and the stage
  vector is a `C^n` function of `(t, y, h)`, then so is the image of that stage vector under the
  stage map.
* `TauCeti.ButcherTableau.contDiff_stages_of_isExplicit`,
  `TauCeti.ButcherTableau.contDiff_increment_of_isExplicit`: for an explicit tableau and a field
  of class `C^n` the stages and the increment function are of class `C^n` in `(t, y, h)`.
-/

public section

open Function

namespace TauCeti

namespace ButcherTableau

variable {s : ℕ} (T : ButcherTableau s) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E} {n : WithTop ℕ∞}

/-- If `f` is `C^n` in `(t, y)` and `K` is a `C^n` function of `(t, y, h)`, then so is the image of
`K` under the stage map. -/
theorem contDiff_stageMap (hf : ContDiff ℝ n (uncurry f)) {K : ℝ × E × ℝ → Fin s → E}
    (hK : ContDiff ℝ n K) :
    ContDiff ℝ n fun q : ℝ × E × ℝ ↦ T.stageMap f q.1 q.2.1 q.2.2 (K q) := by
  refine contDiff_pi.2 fun i ↦ ?_
  simp only [stageMap_apply]
  refine hf.comp (f := fun q : ℝ × E × ℝ ↦ (q.1 + T.c i * q.2.2,
    q.2.1 + q.2.2 • ∑ j, T.A i j • K q j)) ?_
  have hK' (j : Fin s) : ContDiff ℝ n fun q ↦ K q j := contDiff_pi.1 hK j
  fun_prop

/-- For an explicit tableau and a field of class `C^n` in `(t, y)` the stage vector is of class
`C^n` in time, point and step. -/
theorem contDiff_stages_of_isExplicit (hT : T.IsExplicit) (hf : ContDiff ℝ n (uncurry f)) :
    ContDiff ℝ n fun q : ℝ × E × ℝ ↦ T.stages f q.1 q.2.1 q.2.2 := by
  have key : ∀ m : ℕ, ContDiff ℝ n fun q : ℝ × E × ℝ ↦
      (T.stageMap f q.1 q.2.1 q.2.2)^[m] 0 := by
    intro m
    induction m with
    | zero => exact contDiff_const
    | succ m ih =>
      simp only [iterate_succ_apply']
      exact T.contDiff_stageMap hf ih
  simpa only [hT.stages_eq_stageMap_iterate 0] using key s

/-- For an explicit tableau and a field of class `C^n` in `(t, y)` the increment function is of
class `C^n` in time, point and step. -/
theorem contDiff_increment_of_isExplicit (hT : T.IsExplicit) (hf : ContDiff ℝ n (uncurry f)) :
    ContDiff ℝ n fun q : ℝ × E × ℝ ↦ T.increment f q.1 q.2.1 q.2.2 := by
  have hk (i : Fin s) := contDiff_pi.1 (T.contDiff_stages_of_isExplicit hT hf) i
  simp only [increment_def]
  fun_prop

end ButcherTableau

end TauCeti
