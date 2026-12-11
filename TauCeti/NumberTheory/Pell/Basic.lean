/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import Mathlib.NumberTheory.Pell

/-!
# Basic results about Pell equations

This module records the action of norm-one Pell solutions on generalized Pell equations,
using the multiplicativity of the norm in `Zsqrtd`.
-/

public section

namespace Pell.Solution₁

/-- Multiplication by a norm-one Pell solution `a` preserves the equation
`X ^ 2 - m * Y ^ 2 = N` (Keith Conrad, *Pell’s Equation II*, §3). -/
theorem mul_generalizedSolution {m N X Y : ℤ} (a : _root_.Pell.Solution₁ m)
    (h : X ^ 2 - m * Y ^ 2 = N) :
    (a.x * X + m * a.y * Y) ^ 2 - m * (a.y * X + a.x * Y) ^ 2 = N := by
  have ha : Zsqrtd.norm (a : Zsqrtd m) = 1 :=
    Zsqrtd.norm_eq_one_iff_mem_unitary.mpr a.property
  have hb : Zsqrtd.norm (⟨X, Y⟩ : Zsqrtd m) = N := by
    simpa only [Zsqrtd.norm_def, pow_two, mul_assoc] using h
  have hab : (a : Zsqrtd m) * ⟨X, Y⟩ =
      ⟨a.x * X + m * a.y * Y, a.y * X + a.x * Y⟩ := by
    apply Zsqrtd.ext
    · simp only [Zsqrtd.re_mul, Pell.Solution₁.x, Pell.Solution₁.y]
    · simp only [Zsqrtd.im_mul, Pell.Solution₁.x, Pell.Solution₁.y]
      ring
  have hn : Zsqrtd.norm ((a : Zsqrtd m) * ⟨X, Y⟩) = N := by
    rw [Zsqrtd.norm_mul, ha, hb, one_mul]
  rw [hab] at hn
  simpa only [Zsqrtd.norm_def, pow_two, mul_assoc] using hn

end Pell.Solution₁
