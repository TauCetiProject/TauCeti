/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.SumError
import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.StandardModel

/-!
# Knuth's error-free 2Sum transformation

Given two floating-point numbers `a` and `b`, 2Sum returns their rounded sum `s` and the
exact residual `a + b - s`. This permits a second accumulator to collect the errors of a
sequence of additions. The order of the inputs is arbitrary.

Write `x = rnd (s - b)`. The two differences `s - x` and `a - x` are representable. For
an inexact `s - b`, both `s` and `x` have higher exponents than `b`, yet their difference has
magnitude at most `2 |b|`. A similar argument handles `a - x`, using the relative error
bound when the inputs have the same exponent. The other two operations recover the
negated rounding error of `s - b` and the rounding error of `a + b`, both representable.

* `TauCeti.FloatingPointFormat.twoSum_add` proves the identity in every radix, with gradual
  underflow and any nearest-point tie rule. It also covers saturation at the endpoints of
  the finite format. This extension does not model overflow to infinity.
* `TauCeti.FloatingPointFormat.IsRoundToNearest.twoSumArgs_bounded_iff` reduces the six
  no-overflow checks to the first two.

## References

* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., 2018,
  Algorithm 4.4, p. 108, after D. E. Knuth.
* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), Algorithm 3.1 and Theorem 3.2, p. 305.
-/

public section

namespace TauCeti

/-- Knuth's 2Sum algorithm. The first output is the rounded sum and the second estimates
the part lost to rounding. -/
def twoSum (rnd : ℝ → ℝ) (a b : ℝ) : ℝ × ℝ :=
  let s := rnd (a + b)
  let x := rnd (s - b)
  let y := rnd (s - x)
  (s, rnd (rnd (a - x) + rnd (b - y)))

/-- The six exact inputs to the rounding function in 2Sum, in evaluation order. -/
def twoSumArgs (rnd : ℝ → ℝ) (a b : ℝ) : List ℝ :=
  let s := rnd (a + b)
  let x := rnd (s - b)
  let y := rnd (s - x)
  [a + b, s - b, s - x, a - x, b - y, rnd (a - x) + rnd (b - y)]

/-- The two outputs of 2Sum in terms of its rounded intermediate results. -/
theorem twoSum_def (rnd : ℝ → ℝ) (a b : ℝ) :
    twoSum rnd a b =
      let s := rnd (a + b)
      let x := rnd (s - b)
      let y := rnd (s - x)
      (s, rnd (rnd (a - x) + rnd (b - y))) := (rfl)

/-- The sum returned by 2Sum. -/
@[simp] theorem twoSum_fst (rnd : ℝ → ℝ) (a b : ℝ) :
    (twoSum rnd a b).1 = rnd (a + b) := (rfl)

/-- The correction returned by 2Sum. -/
@[simp] theorem twoSum_snd (rnd : ℝ → ℝ) (a b : ℝ) :
    (twoSum rnd a b).2 =
      let s := rnd (a + b)
      let x := rnd (s - b)
      rnd (rnd (a - x) + rnd (b - rnd (s - x))) := (rfl)

/-- The arguments of 2Sum in terms of the rounded sum and the reconstructed summands. -/
theorem twoSumArgs_def (rnd : ℝ → ℝ) (a b : ℝ) :
    twoSumArgs rnd a b =
      let s := rnd (a + b)
      let x := rnd (s - b)
      let y := rnd (s - x)
      [a + b, s - b, s - x, a - x, b - y, rnd (a - x) + rnd (b - y)] := (rfl)

namespace FloatingPointFormat

variable {F : FloatingPointFormat} {rnd : ℝ → ℝ} {a b : ℝ}

namespace IsRoundToNearest

-- When the sum saturates, subtracting b from the endpoint leaves at most |a|.
private theorem abs_sub_le_of_maxFinite_le (h : F.IsRoundToNearest rnd) (hb : b ∈ F.numbers)
    (hΩ : F.maxFinite ≤ |a + b|) : |rnd (a + b) - b| ≤ |a| := by
  rcases le_abs.mp hΩ with hp | hn
  · rw [h.eq_maxFinite_of_le hp, abs_of_nonneg (sub_nonneg.mpr (F.isGreatest_numbers.2 hb))]
    linarith [le_abs_self a]
  · rw [h.eq_neg_maxFinite_of_le (le_neg.mp hn),
      abs_of_nonpos (sub_nonpos.mpr (F.isLeast_numbers.2 hb))]
    linarith [neg_le_abs a]

-- If s - b is inexact, both s and x have higher exponents than b.
private theorem twoSum_exponents (h : F.IsRoundToNearest rnd) (ha : a ∈ F.numbers)
    (hb : b ∈ F.numbers) (hne : rnd (a + b) - b ∉ F.numbers) :
    F.exponent b ≤ F.exponent a ∧ F.exponent b < F.exponent (rnd (a + b)) ∧
      F.exponent b < F.exponent (rnd (rnd (a + b) - b)) ∧
      (F.exponent a = F.exponent b → |a + b| ≤ F.maxFinite) := by
  have hs : a + b ∉ F.numbers := by
    intro hab
    rw [h.eq_of_mem hab, add_sub_cancel_right] at hne
    exact hne ha
  have hs0 : a + b ≠ 0 := fun hz ↦ hs (hz ▸ F.zero_mem_numbers)
  have hd0 : rnd (a + b) - b ≠ 0 := fun hz ↦ hne (hz ▸ F.zero_mem_numbers)
  have es := min_exponent_lt_of_add_not_mem_numbers ha hb hs
  have ed : min (F.exponent (rnd (a + b))) (F.exponent b) <
      F.exponent (rnd (a + b) - b) := by
    simpa only [exponent_neg, ← sub_eq_add_neg] using
      min_exponent_lt_of_add_not_mem_numbers (h.mem_numbers (a + b))
        (F.neg_mem_numbers_iff.2 hb) (by rwa [← sub_eq_add_neg])
  have ers := h.min_exponent_emax_le (a + b)
  have erd := h.min_exponent_emax_le (rnd (a + b) - b)
  have hd : |rnd (a + b) - b| ≤ 2 * |a| := by
    simpa only [abs_sub_comm b, add_sub_cancel_right] using h.abs_sub_le_two_mul hb (a + b)
  -- If a had smaller exponent than b, the two inexact operations would force
  -- two exponent increases, but the distance bound permits at most one.
  have eda := exponent_le_add_one_of_abs_le_two_mul (F := F) hd0 hd
  rcases le_total |a + b| F.maxFinite with hΩ | hΩ
  · have := exponent_le_emax_of_abs_le_maxFinite hs0 hΩ
    refine ⟨?_, ?_, ?_, fun _ ↦ hΩ⟩ <;> omega
  · have ha0 : a ≠ 0 := by
      rintro rfl
      exact hs (by simpa)
    have ea := exponent_le_emax_of_abs_le_maxFinite ha0 (F.abs_le_maxFinite ha)
    have := exponent_mono (F := F) hd0 (h.abs_sub_le_of_maxFinite_le hb hΩ)
    refine ⟨?_, ?_, ?_, fun he ↦ False.elim ?_⟩ <;> omega

-- In the equal-exponent case the two rounding errors together cost at most half
-- the sum of the input magnitudes.
private theorem abs_sub_round_sub_le_max (h : F.IsRoundToNearest rnd)
    (ha : a ∈ F.numbers) (hb : b ∈ F.numbers) (hΩ : |a + b| ≤ F.maxFinite) :
    |a - rnd (rnd (a + b) - b)| ≤ max |a| |b| := by
  refine (h.abs_sub_le_two_mul ha _).trans ?_
  rw [sub_sub_eq_add_sub, abs_sub_comm]
  have herr := (h.hasRelativeError_add ha hb hΩ).1.abs_sub_le
  have hu := mul_le_mul_of_nonneg_right F.unitRoundoff_nearest_le_one_div_four (abs_nonneg (a + b))
  linarith [abs_add_le a b, le_max_left |a| |b|, le_max_right |a| |b|]

private theorem twoSum_differences (h : F.IsRoundToNearest rnd) (ha : a ∈ F.numbers)
    (hb : b ∈ F.numbers) :
    let s := rnd (a + b)
    let x := rnd (s - b)
    s - x ∈ F.numbers ∧ a - x ∈ F.numbers := by
  set s := rnd (a + b)
  have hs : s ∈ F.numbers := h.mem_numbers (a + b)
  by_cases hd : s - b ∈ F.numbers
  · dsimp only
    rw [h.eq_of_mem hd, sub_sub_cancel, sub_sub_eq_add_sub]
    exact ⟨hb, h.add_sub_mem_numbers ha hb⟩
  obtain ⟨eba, ebs, ebx, hΩ⟩ := h.twoSum_exponents ha hb hd
  set x := rnd (s - b)
  have hx : x ∈ F.numbers := h.mem_numbers (s - b)
  have small {z : ℝ} (hz : z ∈ F.numbers) (heb : F.exponent b < F.exponent z)
      (hle : |z - x| ≤ 2 * |b|) : z - x ∈ F.numbers := by
    obtain h0 | h0 := eq_or_ne (z - x) 0
    · rw [h0]
      exact F.zero_mem_numbers
    exact sub_mem_numbers_of_exponent_le hz hx
      ((exponent_le_add_one_of_abs_le_two_mul h0 hle).trans
        (le_min (Int.add_one_le_iff.mpr heb) (Int.add_one_le_iff.mpr ebx)))
  constructor
  · apply small hs ebs
    simpa only [sub_sub_cancel] using h.abs_sub_le_two_mul hs (s - b)
  rcases eba.eq_or_lt with he | he
  · obtain hz | hz := eq_or_ne (a - x) 0
    · rw [hz]
      exact F.zero_mem_numbers
    apply sub_mem_numbers_of_exponent_le ha hx
    have hle : |a - x| ≤ max |a| |b| := h.abs_sub_round_sub_le_max ha hb (hΩ he.symm)
    rcases le_max_iff.mp hle with hle | hle
    · exact (exponent_mono hz hle).trans (le_min le_rfl (he.symm.le.trans ebx.le))
    · exact (exponent_mono hz hle).trans (le_min he.le ebx.le)
  · apply small ha he
    refine (h.abs_sub_le_two_mul ha _).trans ?_
    rw [sub_sub_eq_add_sub, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (le_min_iff.mp (h.abs_sub_add_le_min ha hb)).2 zero_le_two

-- The last four operations are exact. The last subtraction recovers the
-- negative of the error made in the first subtraction.
private theorem twoSum_exact (h : F.IsRoundToNearest rnd) (ha : a ∈ F.numbers)
    (hb : b ∈ F.numbers) :
    let s := rnd (a + b)
    let x := rnd (s - b)
    s - x ∈ F.numbers ∧ a - x ∈ F.numbers ∧ b - (s - x) ∈ F.numbers ∧
      rnd (a - x) + rnd (b - (s - x)) = a + b - s := by
  obtain ⟨hy, hu⟩ := h.twoSum_differences ha hb
  let s := rnd (a + b)
  have hv : b - (s - rnd (s - b)) ∈ F.numbers := by
    have herr := h.add_sub_mem_numbers (h.mem_numbers (a + b)) (F.neg_mem_numbers_iff.2 hb)
    rw [← sub_eq_add_neg] at herr
    have hid : b - (s - rnd (s - b)) = -(s - b - rnd (s - b)) := by ring
    rw [hid, neg_mem_numbers_iff]
    exact herr
  refine ⟨hy, hu, hv, ?_⟩
  rw [h.eq_of_mem hu, h.eq_of_mem hv]
  ring

/-- For nearest rounding on format inputs, the six operations of 2Sum stay in range
exactly when its initial addition and first subtraction do. -/
theorem twoSumArgs_bounded_iff (h : F.IsRoundToNearest rnd) (ha : a ∈ F.numbers)
    (hb : b ∈ F.numbers) :
    (∀ z ∈ twoSumArgs rnd a b, |z| ≤ F.maxFinite) ↔
      |a + b| ≤ F.maxFinite ∧ |rnd (a + b) - b| ≤ F.maxFinite := by
  obtain ⟨hy, hu, hv, he⟩ := h.twoSum_exact ha hb
  simp [twoSumArgs_def, h.eq_of_mem hy, he, F.abs_le_maxFinite hy, F.abs_le_maxFinite hu,
    F.abs_le_maxFinite hv, F.abs_le_maxFinite (h.add_sub_mem_numbers ha hb)]

end IsRoundToNearest

/-- **2Sum is an error-free transformation.** For any radix, operand order and tie rule,
the two outputs sum to the exact input sum. Even if an intermediate result leaves the
finite range this holds for nearest rounding with saturation. -/
theorem twoSum_add (h : F.IsRoundToNearest rnd) (ha : a ∈ F.numbers) (hb : b ∈ F.numbers) :
    (twoSum rnd a b).1 + (twoSum rnd a b).2 = a + b := by
  obtain ⟨hy, -, -, he⟩ := h.twoSum_exact ha hb
  rw [twoSum_fst, twoSum_snd]
  dsimp only
  rw [h.eq_of_mem hy, he, h.eq_of_mem (h.add_sub_mem_numbers ha hb), add_sub_cancel]

end FloatingPointFormat

end TauCeti
