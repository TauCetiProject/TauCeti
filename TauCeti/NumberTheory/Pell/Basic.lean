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

/-- Multiplication by a norm-one solution preserves and reflects every generalized
Pell equation, including the zero level. -/
theorem mul_generalizedSolution_iff {m N X Y : ℤ} (a : _root_.Pell.Solution₁ m) :
    (a.x * X + m * a.y * Y) ^ 2 - m * (a.y * X + a.x * Y) ^ 2 = N ↔
      X ^ 2 - m * Y ^ 2 = N := by
  have ha : Zsqrtd.norm (a : Zsqrtd m) = 1 :=
    Zsqrtd.norm_eq_one_iff_mem_unitary.mpr a.property
  have h := Zsqrtd.norm_mul (a : Zsqrtd m) (⟨X, Y⟩ : Zsqrtd m)
  rw [ha, one_mul] at h
  suffices he : (a.x * X + m * a.y * Y) ^ 2 - m * (a.y * X + a.x * Y) ^ 2 =
      X ^ 2 - m * Y ^ 2 by rw [he]
  simp only [Zsqrtd.norm_def, Zsqrtd.re_mul, Zsqrtd.im_mul] at h
  simpa only [Pell.Solution₁.x, Pell.Solution₁.y, pow_two, mul_assoc, add_comm, mul_comm,
    mul_left_comm] using h

/-- Multiplication by a norm-one Pell solution `a` preserves the equation
`X ^ 2 - m * Y ^ 2 = N` (Keith Conrad, *Pell’s Equation II*, §3). -/
theorem mul_generalizedSolution {m N X Y : ℤ} (a : _root_.Pell.Solution₁ m)
    (h : X ^ 2 - m * Y ^ 2 = N) :
    (a.x * X + m * a.y * Y) ^ 2 - m * (a.y * X + a.x * Y) ^ 2 = N :=
  (mul_generalizedSolution_iff a).mpr h

end Pell.Solution₁
