/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.TwistMap.FiberConj
public import TauCeti.Examples.Dynamics.TwistMap.OpenStrip
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Changing the height coordinate of a twist map: checks

Checks for `TauCeti.IsMonotoneTwistMap.openStripFiberConj`. The map
`(x, y) ↦ (x + log y, y)` of the strip `ℝ × (0, ∞)` (`TauCeti.logShear`) read in the height
`t = log y`, that is conjugated by `(x, y) ↦ (x, log y)`, is the shear `(x, t) ↦ (x + t, t)` of
the plane (`TauCeti.Examples.TwistMapFiberConj.openStripFiberConj_log_logShear`), and the
general theorem shows that it is a monotone twist map of the strip `ℝ × ℝ` for every positive
period; its twist is `∂F₁/∂y · exp t = (1/y) · y = 1`.
-/

public section

noncomputable section

open Set Real

namespace TauCeti.Examples.TwistMapFiberConj

/-- The logarithm, as an open partial homeomorphism from `(0, ∞)` onto `ℝ`. -/
abbrev logPartialHomeomorph : OpenPartialHomeomorph ℝ ℝ :=
  Real.expPartialHomeomorph.symm

/-- Read in the height `t = log y`, the map `(x, y) ↦ (x + log y, y)` is the shear
`(x, t) ↦ (x + t, t)`. -/
theorem openStripFiberConj_log_logShear (p : ℝ × ℝ) :
    openStripFiberConj logPartialHomeomorph logShear p = (p.1 + p.2, p.2) := by
  simp

/-- The conjugate of `(x, y) ↦ (x + log y, y)` by `(x, y) ↦ (x, log y)` is a monotone twist map
of the strip `ℝ × ℝ`. -/
example {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsMonotoneTwistMap ℓ univ (openStripFiberConj logPartialHomeomorph logShear) :=
  IsMonotoneTwistMap.openStripFiberConj (φ := logPartialHomeomorph)
    (isMonotoneTwistMap_logShear hℓ) strictMonoOn_log
    (contDiffOn_log.mono fun _ hy => ne_of_gt hy) contDiff_exp.contDiffOn
    fun y _ => by
      change 0 < deriv Real.exp y
      rw [Real.deriv_exp]
      exact exp_pos y

end TauCeti.Examples.TwistMapFiberConj
