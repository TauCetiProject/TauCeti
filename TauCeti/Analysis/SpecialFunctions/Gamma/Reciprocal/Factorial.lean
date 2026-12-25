/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The reciprocal factorial of a real argument

The reciprocal factorial `Real.invFactorial x = 1 / Γ(x + 1)` extends `n ↦ 1 / n!` from the
natural numbers to all real arguments. Mathlib's convention `Γ(-n) = 0` at the poles makes it
vanish at the negative integers. Sums of products of reciprocal factorials, such as Racah's
formulas for the Clebsch–Gordan coefficients and the 6-j symbol, can therefore be shifted and
telescoped without tracking the ends of their ranges: a term outside the range carries a factor
`0`. The shift `1 / Γ(x + 1 - n) = x (x - 1) ⋯ (x - n + 1) / Γ(x + 1)` holds for every real `x`,
poles included; it is `Real.inv_Gamma_sub_natCast` in this normalization.

## Main results

* `Real.invFactorial_natCast`: `1 / Γ(n + 1) = 1 / n!`.
* `Real.invFactorial_eq_zero_iff`: the reciprocal factorial vanishes exactly at the negative
  integers.
* `Real.invFactorial_sub_natCast`, `Real.invFactorial_sub_one`, `Real.invFactorial_eq_add_one_mul`:
  the shift by `n` and by `1`.
* `Real.invFactorial_natCast_sub_of_le`, `Real.invFactorial_natCast_sub_eq_zero_of_lt`: the
  reciprocal factorial of a difference of natural numbers.
-/

public section

namespace Real

/-- The reciprocal factorial `1 / Γ(x + 1)` of a real argument: it is `1 / n!` at `x = n`, and
`0` at the negative integers. -/
noncomputable def invFactorial (x : ℝ) : ℝ :=
  (Gamma (x + 1))⁻¹

/-- The reciprocal factorial, unfolded. -/
theorem invFactorial_def (x : ℝ) : invFactorial x = (Gamma (x + 1))⁻¹ :=
  (rfl)

/-- At a natural number the reciprocal factorial is `1 / n!`. -/
@[simp] theorem invFactorial_natCast (n : ℕ) : invFactorial n = ((n.factorial : ℕ) : ℝ)⁻¹ := by
  rw [invFactorial, Gamma_nat_eq_factorial]

@[simp] theorem invFactorial_zero : invFactorial 0 = 1 := by
  simpa using invFactorial_natCast 0

@[simp] theorem invFactorial_one : invFactorial 1 = 1 := by
  simpa using invFactorial_natCast 1

@[simp] theorem invFactorial_ofNat (n : ℕ) [n.AtLeastTwo] :
    invFactorial (OfNat.ofNat n : ℝ) = ((n.factorial : ℕ) : ℝ)⁻¹ :=
  invFactorial_natCast n

/-- The reciprocal factorial vanishes exactly at the negative integers. -/
theorem invFactorial_eq_zero_iff (x : ℝ) : invFactorial x = 0 ↔ ∃ n : ℕ, x = -n - 1 := by
  rw [invFactorial, inv_eq_zero, Gamma_eq_zero_iff]
  refine exists_congr fun n ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linarith

/-- The reciprocal factorial vanishes at the negative integers. -/
@[simp] theorem invFactorial_neg_natCast_sub_one (n : ℕ) : invFactorial (-n - 1) = 0 :=
  (invFactorial_eq_zero_iff _).2 ⟨n, rfl⟩

@[simp] theorem invFactorial_neg_one : invFactorial (-1) = 0 := by
  simpa using invFactorial_neg_natCast_sub_one 0

/-- The reciprocal factorial vanishes at a negative integer. -/
theorem invFactorial_intCast_eq_zero_of_neg {n : ℤ} (h : n < 0) : invFactorial n = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -k - 1 := ⟨(-n - 1).toNat, by omega⟩
  push_cast
  exact invFactorial_neg_natCast_sub_one k

/-- **The shift by `n`**: `1 / Γ(x + 1 - n) = x (x - 1) ⋯ (x - n + 1) / Γ(x + 1)` for every real
`x`, including the poles of `Γ`. -/
theorem invFactorial_sub_natCast (x : ℝ) (n : ℕ) :
    invFactorial (x - n) = (descPochhammer ℝ n).eval x * invFactorial x := by
  rw [invFactorial, invFactorial, show x - n + 1 = x + 1 - n by ring, inv_Gamma_sub_natCast,
    add_sub_cancel_right]

/-- **The shift by `1`**: `1 / Γ(x) = x / Γ(x + 1)` for every real `x`, including the poles of
`Γ`. -/
theorem invFactorial_sub_one (x : ℝ) : invFactorial (x - 1) = x * invFactorial x := by
  simpa using invFactorial_sub_natCast x 1

/-- **The shift by `1`**, upwards: `1 / Γ(x + 1) = (x + 1) / Γ(x + 2)` for every real `x`. -/
theorem invFactorial_eq_add_one_mul (x : ℝ) : invFactorial x = (x + 1) * invFactorial (x + 1) := by
  simpa using invFactorial_sub_one (x + 1)

/-- The reciprocal factorial of `x - y` for natural numbers `y ≤ x` is `1 / (x - y)!`. -/
theorem invFactorial_natCast_sub_of_le {x y : ℕ} (h : y ≤ x) :
    invFactorial ((x : ℝ) - y) = (((x - y).factorial : ℕ) : ℝ)⁻¹ := by
  rw [← Nat.cast_sub h, invFactorial_natCast]

/-- The reciprocal factorial of `x - y` for natural numbers `x < y` is `0`. -/
theorem invFactorial_natCast_sub_eq_zero_of_lt {x y : ℕ} (h : x < y) :
    invFactorial ((x : ℝ) - y) = 0 :=
  (invFactorial_eq_zero_iff _).2 ⟨y - x - 1, by
    rw [Nat.cast_sub (by omega), Nat.cast_sub h.le]
    ring⟩

end Real
