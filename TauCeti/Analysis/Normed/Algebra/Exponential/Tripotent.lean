/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Module
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# The exponential along an element with `x³ = x`

If an element `x` of a real Banach algebra satisfies `x * x * x = x`, then
`exp (t • x) = 1 + sinh t • x + (cosh t - 1) • x²`. Such an `x` is the difference of the orthogonal
idempotents `(x² + x) / 2` and `(x² - x) / 2`, on whose ranges it acts by `1` and `-1`. The formula
is the matrix form of a one-parameter group of hyperbolic rotations.

## Main results

* `NormedSpace.exp_smul_of_mul_mul_self_eq_self`: the formula for `exp (t • x)`.
-/

public section

namespace NormedSpace

/-- If `x * x * x = x`, then `exp (t • x) = 1 + sinh t • x + (cosh t - 1) • x²`. -/
theorem exp_smul_of_mul_mul_self_eq_self {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {x : 𝔸} (hx : x * x * x = x) (t : ℝ) :
    exp (t • x) = 1 + Real.sinh t • x + (Real.cosh t - 1) • (x * x) := by
  have h4 : x * x * (x * x) = x * x := by rw [← mul_assoc, hx]
  have h3 : x * (x * x) = x := by rw [← mul_assoc, hx]
  -- `x = e - f` for the orthogonal idempotents `e = (x² + x) / 2` and `f = (x² - x) / 2`.
  set e : 𝔸 := (2 : ℝ)⁻¹ • (x * x + x) with he
  set f : 𝔸 := (2 : ℝ)⁻¹ • (x * x - x) with hf
  have hee : IsIdempotentElem e := by
    rw [IsIdempotentElem, he, smul_mul_smul_comm, add_mul, mul_add, mul_add, h4, hx, h3]
    module
  have hff : IsIdempotentElem f := by
    rw [IsIdempotentElem, hf, smul_mul_smul_comm, sub_mul, mul_sub, mul_sub, h4, hx, h3]
    module
  have hef : e * f = 0 := by
    rw [he, hf, smul_mul_smul_comm, add_mul, mul_sub, mul_sub, h4, hx, h3]
    module
  have hfe : f * e = 0 := by
    rw [he, hf, smul_mul_smul_comm, sub_mul, mul_add, mul_add, h4, hx, h3]
    module
  have hsum : t • x = t • e + (-t) • f := by
    rw [he, hf]
    module
  have hc : Commute (t • e) ((-t) • f) :=
    (Commute.smul_left (show Commute e f from hef.trans hfe.symm) t).smul_right (-t)
  have : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  rw [hsum, exp_add_of_commute hc, hee.exp_smul, hff.exp_smul, ← Real.exp_eq_exp_ℝ,
    Real.sinh_eq, Real.cosh_eq]
  simp only [add_mul, mul_add, sub_mul, mul_sub, hef, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, smul_zero]
  rw [he, hf]
  module

end NormedSpace
