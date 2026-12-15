/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.Basic
public import TauCeti.NumericalAnalysis.FloatingPoint.Spacing

/-!
# Sterbenz's lemma and exact subtraction

In a floating-point format with gradual underflow, the difference of two nearby numbers is again
a number of the format, so that every rounding function computes it without error.

The underlying fact does not need signs: if `x` and `y` are numbers of the format and
`|x - y| ≤ min |x| |y|`, then `x - y` is a number. Indeed, if `y` is the operand of smaller
magnitude, then both `x` and `y` are integral multiples of the quantum of `y`, and so is `x - y`,
whose magnitude is at most `|y|` and so needs no more digits than `y`. Sterbenz's lemma is the
case `y / 2 ≤ x ≤ 2 * y`, which forces `0 ≤ x`, `0 ≤ y` and `|x - y| ≤ min x y`. Because the
subnormal numbers are numbers of the format, no hypothesis excluding underflow is needed.

## Main results

* `TauCeti.FloatingPointFormat.sub_mem_numbers_of_abs_sub_le_min`: a difference of two numbers
  that is no larger in magnitude than either of them is a number.
* `TauCeti.FloatingPointFormat.sub_mem_numbers_of_half_le_of_le_two_mul`: **Sterbenz's lemma**.
* `TauCeti.FloatingPointFormat.IsRounding.sub_eq_coe_of_half_le_of_le_two_mul`,
  `TauCeti.FloatingPointFormat.IsRoundToNearest.sub_eq_of_half_le_of_le_two_mul`: under the
  hypotheses of Sterbenz's lemma, every rounding function returns `x - y` itself.

## References

* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., 2018,
  Lemma 4.1, p. 101.
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, SIAM, 1996, Theorem 2.5,
  p. 50, which has an additional hypothesis excluding underflow.

The statements of Sterbenz's lemma and of the bounded-difference lemma behind it are adapted from
`sub_mem_numbers_of_half_le_of_le_two_mul` and `sub_mem_numbers_of_nonneg_of_sub_le` in
B. Braams, `lean-NASC`, file `NASC/FloatingPoint/Basic.lean`
(<https://github.com/bjbraams/lean-NASC>).
-/

public section

namespace TauCeti

namespace FloatingPointFormat

variable {F : FloatingPointFormat} {x y : ℝ}

/-- If the difference of two numbers of the format is at most the smaller of their magnitudes,
in magnitude, then it is a number of the format. -/
theorem sub_mem_numbers_of_abs_sub_le_min (hx : x ∈ F.numbers) (hy : y ∈ F.numbers)
    (h : |x - y| ≤ min |x| |y|) : x - y ∈ F.numbers := by
  wlog hyx : |y| ≤ |x| generalizing x y
  · rw [← neg_mem_numbers_iff, neg_sub]
    exact this hy hx (by rwa [abs_sub_comm, min_comm]) (le_of_not_ge hyx)
  rw [min_eq_right hyx] at h
  obtain rfl | hy0 := eq_or_ne y 0
  · rwa [sub_zero]
  -- `x` and `y` are integral multiples `N * q` and `M * q` of the quantum `q` of `y`
  obtain ⟨N, hN⟩ := exists_int_mul_quantum (x := y) hx (exponent_mono hy0 hyx)
  have hv : F.value (N - F.integralSignificand y) (F.exponent y) = x - y := by
    rw [value_exponent, Int.cast_sub, sub_mul, ← hN, F.integralSignificand_mul_quantum hy]
  -- `|N - M| * q = |x - y| ≤ |y| < β ^ p * q`
  have hlt : |((N - F.integralSignificand y : ℤ) : ℝ)| * F.quantum y <
      (F.radix : ℝ) ^ F.precision * F.quantum y :=
    calc |((N - F.integralSignificand y : ℤ) : ℝ)| * F.quantum y
        = |x - y| := by rw [← hv, value_exponent, abs_mul, abs_of_pos (F.quantum_pos y)]
      _ ≤ |y| := h
      _ < (F.radix : ℝ) ^ F.precision * F.quantum y := F.abs_lt_radix_pow_mul_quantum y
  refine F.mem_numbers_iff.2 ⟨_, _, F.valid_iff.2 ⟨?_, ?_⟩, hv⟩
  · exact_mod_cast lt_of_mul_lt_mul_right hlt (F.quantum_pos y).le
  · exact ((F.valid_iff).1 (F.valid_integralSignificand hy hy0)).2

/-- **Sterbenz's lemma**: if `x` and `y` are numbers of the format with `y / 2 ≤ x ≤ 2 * y`,
then `x - y` is a number of the format. -/
theorem sub_mem_numbers_of_half_le_of_le_two_mul (hx : x ∈ F.numbers) (hy : y ∈ F.numbers)
    (h₁ : y / 2 ≤ x) (h₂ : x ≤ 2 * y) : x - y ∈ F.numbers := by
  have hy0 : 0 ≤ y := by linarith only [h₁, h₂]
  have hx0 : 0 ≤ x := by linarith only [h₁, hy0]
  refine sub_mem_numbers_of_abs_sub_le_min hx hy ?_
  rw [abs_of_nonneg hx0, abs_of_nonneg hy0, le_min_iff, abs_le, abs_le]
  exact ⟨⟨by linarith only [h₁], by linarith only [hy0]⟩,
    ⟨by linarith only [hx0], by linarith only [h₂]⟩⟩

/-- **Exact subtraction**: under the hypotheses of Sterbenz's lemma, a rounding function of any
mode returns the difference `x - y` itself. -/
theorem IsRounding.sub_eq_coe_of_half_le_of_le_two_mul {mode : RoundingMode} {rnd : ℝ → EReal}
    (h : F.IsRounding mode rnd) (hx : x ∈ F.numbers) (hy : y ∈ F.numbers) (h₁ : y / 2 ≤ x)
    (h₂ : x ≤ 2 * y) : rnd (x - y) = ((x - y : ℝ) : EReal) :=
  h.eq_coe_of_mem (sub_mem_numbers_of_half_le_of_le_two_mul hx hy h₁ h₂)

/-- **Exact subtraction**, for a real round-to-nearest function: under the hypotheses of
Sterbenz's lemma, it returns the difference `x - y` itself. -/
theorem IsRoundToNearest.sub_eq_of_half_le_of_le_two_mul {rnd : ℝ → ℝ}
    (h : F.IsRoundToNearest rnd) (hx : x ∈ F.numbers) (hy : y ∈ F.numbers) (h₁ : y / 2 ≤ x)
    (h₂ : x ≤ 2 * y) : rnd (x - y) = x - y :=
  h.eq_of_mem (sub_mem_numbers_of_half_le_of_le_two_mul hx hy h₁ h₂)

end FloatingPointFormat

end TauCeti
