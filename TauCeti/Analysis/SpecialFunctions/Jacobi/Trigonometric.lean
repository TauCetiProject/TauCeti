/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.HalfAngle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Trigonometric evaluation of Jacobi polynomials

`Polynomial.eval_cos_jacobi_natCast` expands a Jacobi polynomial with natural parameters
at `cos β` in half-angle powers. This gives the polynomial factor in trigonometric
representations of Wigner's small `d`-functions, for every real angle.

## References

* NIST *Digital Library of Mathematical Functions*, 18.5.8, <https://dlmf.nist.gov/18.5>.
-/

public section

open Finset

namespace Polynomial

/-- The Jacobi polynomial with natural parameters at `cos β`, in half-angle powers:
`P_r^{(a,b)}(cos β) = ∑_{j ≤ r} C(r + a, j) C(r + b, r - j) (-1)^{r-j} cos(β/2)^{2j}
sin(β/2)^{2(r-j)}`. -/
theorem eval_cos_jacobi_natCast (a b r : ℕ) (β : ℝ) :
    (jacobi (a : ℝ) (b : ℝ) r).eval (Real.cos β) =
      ∑ j ∈ range (r + 1), ((r + a).choose j * (r + b).choose (r - j) : ℕ) * (-1) ^ (r - j) *
        Real.cos (β / 2) ^ (2 * j) * Real.sin (β / 2) ^ (2 * (r - j)) := by
  have hm : Real.cos β - 1 = -2 * Real.sin (β / 2) ^ 2 := by
    linarith [TauCeti.sin_half_sq β]
  have hp : Real.cos β + 1 = 2 * Real.cos (β / 2) ^ 2 := by
    linarith [TauCeti.cos_half_sq β]
  rw [jacobi_def, eval_smul, eval_finsetSum, Rat.smul_def, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hb : b + j + (r - j) = r + b := by omega
  have ha : a + (r - j) + j = r + a := by omega
  rw [eval_smul, smul_eq_mul, eval_mul, eval_pow, eval_pow, eval_sub, eval_add, eval_X, eval_one,
    hm, hp, jacobiCoeff_natCast, hb, ha]
  have h2 : (2 : ℝ) ^ r = 2 ^ (r - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hj']
  push_cast
  rw [h2, mul_pow, mul_pow, ← pow_mul, ← pow_mul, neg_pow, mul_comm (2 : ℕ) (r - j),
    mul_comm (2 : ℕ) j]
  field_simp

end Polynomial
