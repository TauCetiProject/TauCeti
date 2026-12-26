/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.EulerDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Shifted Euler differentiation

The shifted operator adds multiplication by a complex exponent to Euler differentiation.
Its iterates act on the holomorphic factor after removing a complex power.
-/

public noncomputable section

namespace TauCeti

/-- Iteration of the shifted Euler operator `α + θ`, acting on the holomorphic Frobenius
factor after `q^α` has been removed. -/
def shiftedIteratedEulerDeriv (α : ℂ) : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, f => f
  | n + 1, f => fun q ↦
      α * shiftedIteratedEulerDeriv α n f q +
        q * deriv (shiftedIteratedEulerDeriv α n f) q

/-- The zeroth shifted Euler iterate is the original function. -/
@[simp] theorem shiftedIteratedEulerDeriv_zero (α : ℂ) (f : ℂ → ℂ) :
    shiftedIteratedEulerDeriv α 0 f = f := by simp only [shiftedIteratedEulerDeriv]

@[simp] theorem shiftedIteratedEulerDeriv_succ (α : ℂ) (n : ℕ) (f : ℂ → ℂ) (q : ℂ) :
    shiftedIteratedEulerDeriv α (n + 1) f q =
      α * shiftedIteratedEulerDeriv α n f q +
        q * deriv (shiftedIteratedEulerDeriv α n f) q := by
  simp only [shiftedIteratedEulerDeriv]

end TauCeti
