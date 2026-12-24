/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DysonSeries
public import Mathlib.Topology.Path

/-!
# The propagator of a linear equation as a path

For a continuous path `p` in a complete normed algebra, the left Dyson series
`TauCeti.dysonSeriesLeft p` is the propagator of the linear equation `Γ' t = p t * Γ t`. On the unit
interval it is a path from the identity to the return map `dysonSeriesLeft p 1`
(`TauCeti.propagatorPath`), the form in which Conley–Zehnder and Maslov indices take it.

## Main definitions

* `TauCeti.propagatorPath`: the propagator of a continuous path on `[0, 1]`, as a path from the
  identity to its return map.
-/

public section

noncomputable section

open unitInterval

namespace TauCeti

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] {p : ℝ → B}

/-- The **propagator** `t ↦ dysonSeriesLeft p t` of a continuous path `p` on `[0, 1]`, as a path
from the identity to the return map `dysonSeriesLeft p 1`. -/
@[expose]
def propagatorPath (hp : Continuous p) : Path (1 : B) (dysonSeriesLeft p 1) where
  toFun t := dysonSeriesLeft p t
  continuous_toFun := (continuous_dysonSeriesLeft hp).comp continuous_subtypeVal
  source' := by simp [dysonSeriesLeft_zero]
  target' := by simp

@[simp]
theorem propagatorPath_apply (hp : Continuous p) (t : I) :
    propagatorPath hp t = dysonSeriesLeft p t :=
  (rfl)

end TauCeti
