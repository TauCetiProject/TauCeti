/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Transferring bounds between real powers of the same base

A bound for one power `x ^ a` of a nonnegative real number `x` gives bounds for `x` and for its
powers with other exponents. In the results below, `x = 0` is allowed, and where possible nothing is
assumed about the sign of `a`.

## Main results

* `Real.rpow_mem_Ioo_iff`: for `a > 0`, `x ^ a` lies in `(0, 1)` if and only if `x` does.
* `Real.rpow_le_of_rpow_le_of_le_one`, `Real.rpow_lt_of_rpow_le_of_lt_one`: for `x ≤ 1`, an upper
  bound for `x ^ a` holds for larger positive exponents, and it is strict if `x < 1`.
* `Real.rpow_lt_of_rpow_le_of_one_lt`: an upper bound `d > 1` for `x ^ a` is a strict bound for
  smaller positive exponents.
-/

public section

namespace Real

variable {x a b c : ℝ}

/-- For a positive exponent, a power of a nonnegative number lies in `(0, 1)` if and only if the
number does. -/
theorem rpow_mem_Ioo_iff (hx : 0 ≤ x) (ha : 0 < a) : x ^ a ∈ Set.Ioo 0 1 ↔ x ∈ Set.Ioo 0 1 := by
  refine and_congr ⟨fun h ↦ hx.lt_of_ne' fun h₀ ↦ h.ne' ?_, fun h ↦ rpow_pos_of_pos h a⟩
    (rpow_lt_one_iff' hx ha)
  rw [h₀, zero_rpow ha.ne']

/-- If some real power of `x ≤ 1` is smaller than `1`, then `x < 1`. -/
theorem lt_one_of_rpow_lt_one (hx : x ≤ 1) (h : x ^ a < 1) : x < 1 :=
  hx.lt_of_ne fun h₁ ↦ h.ne (by rw [h₁, one_rpow])

/-- For `x ∈ [0, 1]`, an upper bound for `x ^ a` is one for `x ^ b` for every positive `b ≥ a`. -/
theorem rpow_le_of_rpow_le_of_le_one (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (h : x ^ a ≤ c) (hb : 0 < b)
    (hab : a ≤ b) : x ^ b ≤ c := by
  have hc := (rpow_nonneg hx₀ a).trans h
  rcases hx₀.eq_or_lt with rfl | hx₀
  · rwa [zero_rpow hb.ne']
  · exact (rpow_le_rpow_of_exponent_ge hx₀ hx₁ hab).trans h

/-- For `x ∈ [0, 1)`, a positive upper bound for `x ^ a` is a strict one for `x ^ b` for every
positive `b > a`. -/
theorem rpow_lt_of_rpow_le_of_lt_one (hx₀ : 0 ≤ x) (hx₁ : x < 1) (hc : 0 < c) (h : x ^ a ≤ c)
    (hb : 0 < b) (hab : a < b) : x ^ b < c := by
  rcases hx₀.eq_or_lt with rfl | hx₀
  · rwa [zero_rpow hb.ne']
  · exact (rpow_lt_rpow_of_exponent_gt hx₀ hx₁ hab).trans_le h

/-- For `x ≥ 0`, an upper bound `c > 1` for `x ^ a` is a strict one for `x ^ b` for every positive
`b < a`. -/
theorem rpow_lt_of_rpow_le_of_one_lt (hx : 0 ≤ x) (hc : 1 < c) (h : x ^ a ≤ c) (hb : 0 < b)
    (hba : b < a) : x ^ b < c := by
  rcases le_or_gt x 1 with hx₁ | hx₁
  · exact (rpow_le_one hx hx₁ hb.le).trans_lt hc
  · exact (rpow_lt_rpow_of_exponent_lt hx₁ hba).trans_le h

end Real
