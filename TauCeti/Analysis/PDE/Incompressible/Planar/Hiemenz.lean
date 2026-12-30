/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Hiemenz stagnation-point flow

For unit viscosity and outer velocity `x`, the Hiemenz field `(x f′(y), -f(y))` satisfies
the divergence equation identically. The tangential momentum equation with pressure
gradient `-x` reduces away from the axis to the Falkner–Skan equation with parameter one.

These are identities of total derivatives. Regularity, wall data and matching at infinity
are separate requirements for a classical boundary layer solution.
-/

public section

namespace TauCeti

/-- The divergence and momentum residuals of the Hiemenz field. The momentum residual
factors through the streamwise coordinate, so it vanishes on the axis for every profile. -/
theorem hiemenz_residuals (f : ℝ → ℝ) (x y : ℝ) :
    let U := fun x y : ℝ => x * deriv f y
    let V := fun y => -f y
    deriv (fun t => U t y) x + deriv V y = 0 ∧
      U x y * deriv (fun t => U t y) x + V y * deriv (U x) y -
        deriv (deriv (U x)) y - x =
        -x * (iteratedDeriv 3 f y + f y * iteratedDeriv 2 f y + 1 - deriv f y ^ 2) := by
  dsimp only
  simp only [deriv_mul_const_field', deriv_const_mul_field', deriv_id'', deriv.fun_neg,
    iteratedDeriv_succ, iteratedDeriv_zero]
  constructor <;> ring

/-- Testing the stationary Prandtl momentum equation at every positive streamwise
coordinate is equivalent to the Hiemenz equation at the given height. -/
theorem hiemenz_momentum_iff (f : ℝ → ℝ) (y : ℝ) :
    let U := fun x y : ℝ => x * deriv f y
    (∀ x : ℝ, 0 < x → U x y * deriv (fun t => U t y) x + (-f y) * deriv (U x) y -
      deriv (deriv (U x)) y = x) ↔
      iteratedDeriv 3 f y + f y * iteratedDeriv 2 f y + 1 - deriv f y ^ 2 = 0 := by
  dsimp only
  constructor
  · intro h
    have he := (hiemenz_residuals f 1 y).2
    rw [h 1 zero_lt_one, sub_self] at he
    simpa only [neg_one_mul, neg_eq_zero] using he.symm
  · intro h x _
    apply sub_eq_zero.mp
    rw [(hiemenz_residuals f x y).2, h, mul_zero]

end TauCeti
