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

If the exponent of the difference is at most both input exponents, the two inputs are
integral multiples of the quantum of the difference. Thus the difference is representable.
For a nonzero difference this exponent condition follows from `|x - y| ≤ min |x| |y|`.
Sterbenz's lemma is the case `y / 2 ≤ x ≤ 2 * y`, which forces `0 ≤ x`, `0 ≤ y` and
`|x - y| ≤ min x y`. Gradual underflow lets the result include subnormal differences.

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

/-- Subtraction is exact if the exponent of the difference does not exceed either input
exponent. The operands need not have the same sign. -/
theorem sub_mem_numbers_of_exponent_le {a b : ℝ} (ha : a ∈ F.numbers) (hb : b ∈ F.numbers)
    (he : F.exponent (a - b) ≤ min (F.exponent a) (F.exponent b)) :
    a - b ∈ F.numbers := by
  obtain rfl | ha0 := eq_or_ne a 0
  · simpa using hb
  obtain ⟨m, hm⟩ := exists_int_mul_quantum ha (le_min_iff.mp he).1
  obtain ⟨n, hn⟩ := exists_int_mul_quantum hb (le_min_iff.mp he).2
  have hemax := exponent_le_emax_of_abs_le_maxFinite ha0 (F.abs_le_maxFinite ha)
  refine (mem_numbers_iff_exists_int_mul_quantum ((le_min_iff.mp he).1.trans hemax)).2
    ⟨m - n, ?_⟩
  rw [Int.cast_sub, sub_mul, ← hm, ← hn]

/-- If the difference of two numbers of the format is at most the smaller of their magnitudes,
in magnitude, then it is a number of the format. -/
theorem sub_mem_numbers_of_abs_sub_le_min (hx : x ∈ F.numbers) (hy : y ∈ F.numbers)
    (h : |x - y| ≤ min |x| |y|) : x - y ∈ F.numbers := by
  obtain hz | hz := eq_or_ne (x - y) 0
  · rw [hz]
    exact F.zero_mem_numbers
  exact sub_mem_numbers_of_exponent_le hx hy
    (le_min (exponent_mono hz (le_min_iff.mp h).1) (exponent_mono hz (le_min_iff.mp h).2))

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
