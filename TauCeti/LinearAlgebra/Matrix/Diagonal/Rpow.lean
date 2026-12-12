/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Real powers of diagonal linear maps

For a finite basis `B` of a real module and strictly positive scalars `lam : ι → ℝ`, the
diagonal linear maps `Matrix.toLin B B (Matrix.diagonal (fun i ↦ lam i ^ s))` form a
one-parameter family closed under composition (`Matrix.toLin_diagonal_rpow_comp`).

## Main results

* `Matrix.toLin_diagonal_rpow_comp`: composition law for diagonal real powers on a real module.
-/

public section

open Module

namespace Matrix

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid V] [Module ℝ V]

/-- Composing diagonal real powers `lam ^ s` and `lam ^ t` yields `lam ^ (s + t)`. -/
theorem toLin_diagonal_rpow_comp (B : Basis ι ℝ V) {lam : ι → ℝ}
    (hlam : ∀ i, 0 < lam i) (s t : ℝ) :
    (Matrix.toLin B B (Matrix.diagonal (fun i ↦ lam i ^ s))).comp
      (Matrix.toLin B B (Matrix.diagonal (fun i ↦ lam i ^ t))) =
      Matrix.toLin B B (Matrix.diagonal (fun i ↦ lam i ^ (s + t))) := by
  rw [← Matrix.toLin_mul B B B, Matrix.diagonal_mul_diagonal]
  congr 2
  ext i
  exact (Real.rpow_add (hlam i) s t).symm

end Matrix
