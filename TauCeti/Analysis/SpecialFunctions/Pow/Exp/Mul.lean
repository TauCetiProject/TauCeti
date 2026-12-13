/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Continuity of exponential weights times real powers

For continuous real-valued functions, a real exponential weight times a nonnegative
power of an absolute value is continuous.
-/

public section

/-- The product of a continuous exponential weight and a nonnegative power of an absolute value
is continuous. -/
theorem Continuous.exp_mul_abs_rpow {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {p : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hp : 0 ≤ p) :
    Continuous (fun x ↦ Real.exp (f x) * |g x| ^ p) :=
  (Real.continuous_exp.comp hf).mul (hg.abs.rpow_const fun _ ↦ Or.inr hp)
