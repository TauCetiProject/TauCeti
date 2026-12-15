/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.ZMod.Basic
import TauCeti.RingTheory.AdicCompletion.FactorialPower.TaylorWiles

/-!
# Checks for the Taylor–Wiles projector

Take `p = 7`, one auxiliary prime, and residual Frobenius eigenvalues `2` and `4`, so that
`P = (X - 2) * (X - 4)` and the selected root is `2`, with `q = X - 4`. On
`𝔽₇ × 𝔽₇ × 𝔽₇` let `V` act by `2`, `4` and `1` on the three lines. Then `q (V)` acts by `-2`, `0`
and `-3`, and the Taylor–Wiles projector is `(1, 0, 1)`: it keeps the line with eigenvalue `2`,
kills the line with eigenvalue `4`, and also keeps the third line, where `V` acts by `1`, which is
not a root of `P`. So the projector cuts out the summand at the selected eigenvalue only when every
eigenvalue of `V` is a root of `P`.

If the selected root is a double root, for instance `P = (X - 2) ^ 2` and `q = X - 2`, then `q`
vanishes at the selected root, and the projector kills the line where `V` acts by `2` instead of
keeping it.
-/

namespace TauCeti.TaylorWilesProjectorChecks

open Polynomial Filter
open scoped Nat

/-- On `𝔽₇ × 𝔽₇ × 𝔽₇` with `V = (2, 4, 1)` and `q = X - 4`, the Taylor–Wiles projector is
`(1, 0, 1)`. -/
example : (⊥ : Ideal (ZMod 7)).taylorWilesProjector (Finset.univ : Finset Unit)
    (fun _ ↦ X - C 4) (fun _ ↦ ((2, 4, 1) : ZMod 7 × ZMod 7 × ZMod 7)) = (1, 0, 1) := by
  rw [Ideal.taylorWilesProjector_def]
  simp only [Finset.univ_unique, Finset.prod_singleton, map_sub, aeval_X, aeval_C]
  refine Ideal.factorialIdempotent_eq_of_eventually_sub_mem fun _ ↦
    (eventually_ge_atTop 6).mono fun n hn ↦ ?_
  -- `n !` is a positive multiple of `6`, and `(2 - 4, 4 - 4, 1 - 4) ^ 6 = (1, 0, 1)`.
  obtain ⟨m, hm⟩ := Nat.dvd_factorial (by norm_num) hn
  have hm0 : m ≠ 0 := by rintro rfl; simp [Nat.factorial_ne_zero] at hm
  have h1 : IsIdempotentElem ((1, 0, 1) : ZMod 7 × ZMod 7 × ZMod 7) :=
    isIdempotentElem_iff.mpr (by decide)
  rw [hm, pow_mul, show (((2, 4, 1) : ZMod 7 × ZMod 7 × ZMod 7) -
    algebraMap (ZMod 7) (ZMod 7 × ZMod 7 × ZMod 7) 4) ^ 6 = (1, 0, 1) by decide,
    h1.pow_eq hm0, sub_self]
  exact Submodule.zero_mem _

/-- If the selected root `2` is a double root, so that `q = X - 2`, the Taylor–Wiles projector
kills the line where `V` acts by `2`. -/
example : (⊥ : Ideal (ZMod 7)).taylorWilesProjector (Finset.univ : Finset Unit)
    (fun _ ↦ X - C 2) (fun _ ↦ (2 : ZMod 7)) = 0 := by
  simp [Ideal.taylorWilesProjector_def]

end TauCeti.TaylorWilesProjectorChecks
