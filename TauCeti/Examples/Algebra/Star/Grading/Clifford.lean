/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.LinearCombination
public import TauCeti.Algebra.Star.Grading.Clifford

/-!
# Off-diagonal blocks in the matrix model of `Cl₂`

In the matrix model of `Cl₂` in `M₂(ℂ)` (`TauCeti.Clifford₂`), graded by `diag(1, -1)`, an odd
element `s e₂ + t e₁` maps the even summand to the odd one by multiplication with `t - i s`, which
is `-i z` for `z = s + i t`. For real `s, t`, the element `s e₁ + t e₂` does so by `s - i t`, the
complex conjugate of `z`. Also, an identity between sign exponents in `ZMod 2`.
-/

public section

noncomputable section

open Complex Matrix

namespace TauCeti.Clifford₂

/-- The even-to-odd block of `s e₂ + t e₁` is `t - i s = -i (s + i t)`. -/
example (s t : ℂ) : (s • e₂ + t • e₁) 1 0 = t - I * s ∧ t - I * s = -I * (s + I * t) := by
  refine ⟨?_, by linear_combination t * I_mul_I⟩
  simp only [e₁, e₂, smul_of, smul_cons, smul_eq_mul, mul_zero, mul_one, mul_neg, smul_empty,
    Matrix.add_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one]
  ring

/-- The even-to-odd block of `s e₁ + t e₂` is `s - i t`, the conjugate of `s + i t` for real
`s, t`. -/
example (s t : ℝ) : ((s : ℂ) • e₁ + (t : ℂ) • e₂) 1 0 = starRingEnd ℂ (s + I * t) := by
  simp only [e₁, e₂, smul_of, smul_cons, smul_eq_mul, mul_zero, mul_one, mul_neg, smul_empty,
    Matrix.add_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one, map_add,
    map_mul, conj_ofReal, conj_I]
  ring

/-- In `ZMod 2`, `p q + (p + q) r = q r + p (q + r)`: the two ways of collecting the sign
exponents of a threefold product of graded elements agree modulo two. -/
example : ∀ p q r : ZMod 2, p * q + (p + q) * r = q * r + p * (q + r) := by decide

end TauCeti.Clifford₂
