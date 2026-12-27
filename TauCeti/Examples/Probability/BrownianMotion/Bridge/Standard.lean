/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Bridge.Standard

/-!
# Examples for the standard Brownian bridge

The variance `t (1 - t)` of the bridge at time `t` vanishes exactly at the end points of `[0, 1]`,
where the bridge is almost surely `0`.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval TauCeti

/-- The variance of a Brownian bridge at time `t` is `0` exactly when `t = 0` or `t = 1`. -/
example {Ω : Type*} [MeasurableSpace Ω] {b : Ω → C(I, ℝ)} {P : Measure Ω}
    (hb : IsBrownianBridge b P) (t : I) : Var[fun ω ↦ b ω t; P] = 0 ↔ t = 0 ∨ t = 1 := by
  rw [hb.variance_eval, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)), Set.Icc.coe_eq_zero,
    Set.Icc.coe_eq_one]
