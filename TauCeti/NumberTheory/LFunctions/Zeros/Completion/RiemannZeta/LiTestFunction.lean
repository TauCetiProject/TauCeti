/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic

/-!
# Li test functions

We define `liTestFunction` and compute its values at index zero and input one, as well as
its behavior under conjugation and under the reflection `s ↦ 1 - conj s` used in Li pairings.

## References

* J. C. Lagarias, *Li coefficients for automorphic L-functions*, arXiv:math/0404394v4,
  Theorem 3.1, equations (3.3)–(3.4).
-/

public section

open scoped ComplexConjugate

namespace TauCeti.LFunctions

/-- The Li test function `Gₙ(s) = 1 - (1 - 1 / s) ^ n`. -/
noncomputable def liTestFunction (n : ℕ) (s : ℂ) : ℂ :=
  1 - (1 - 1 / s) ^ n

/-- Evaluating the `n`-th Li test function at `s` gives `1 - (1 - 1 / s) ^ n`. -/
@[simp]
theorem liTestFunction_apply (n : ℕ) (s : ℂ) : liTestFunction n s = 1 - (1 - 1 / s) ^ n := by
  rfl

/-- The zeroth Li test function vanishes at every `s`. -/
theorem liTestFunction_zero (s : ℂ) : liTestFunction 0 s = 0 := by
  simp only [liTestFunction_apply, pow_zero, sub_self]

/-- Every Li test function of positive index takes the value `1` at input `1`. -/
theorem liTestFunction_one (n : ℕ) : liTestFunction (n + 1) 1 = 1 := by
  simp only [liTestFunction_apply, div_one, sub_self, zero_pow (Nat.succ_ne_zero n), sub_zero]

/-- The Li test functions commute with complex conjugation. -/
theorem liTestFunction_conj (n : ℕ) (s : ℂ) :
    liTestFunction n (conj s) = conj (liTestFunction n s) := by
  simp only [liTestFunction_apply, map_sub, map_one, map_pow, map_div₀]

/-- At the reflected input `1 - s`, the Li test function is
`1 - (s / (s - 1)) ^ n` provided `s ≠ 1`. -/
theorem liTestFunction_one_sub (n : ℕ) {s : ℂ} (hs : s ≠ 1) :
    liTestFunction n (1 - s) = 1 - (s / (s - 1)) ^ n := by
  have hratio : 1 - 1 / (1 - s) = s / (s - 1) := by
    rw [one_sub_div (sub_ne_zero.mpr hs.symm), sub_sub_cancel_left, ← neg_sub s 1,
      neg_div_neg_eq]
  rw [liTestFunction_apply, hratio]

/-- At the reflected input `1 - conj s`, the conjugated Li test function is
`1 - (s / (s - 1)) ^ n` provided `s ≠ 1`. -/
theorem liTestFunction_one_sub_conj (n : ℕ) {s : ℂ} (hs : s ≠ 1) :
    conj (liTestFunction n (1 - conj s)) = 1 - (s / (s - 1)) ^ n := by
  rw [← liTestFunction_conj, map_sub, map_one, Complex.conj_conj,
    liTestFunction_one_sub n hs]

end TauCeti.LFunctions
