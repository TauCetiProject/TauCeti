/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.FastTwoSum
import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.StandardModel

/-!
# Kahan's compensated summation

Kahan's compensated summation adds the terms `x₀, x₁, …` of a list recursively, carrying beside
the running sum `s` a correction `e` that estimates the part of the exact sum lost to rounding.
From `s = e = 0`, each term `x` is processed by

  `y = ∘(x + e)`, `t = ∘(s + y)`, `e = ∘(∘(s - t) + y)`, `s = t`,

and the result is the final `s`. The correction `∘(∘(s - t) + y)` recovers the negated rounding
error `s + y - t` of the addition whenever the subtraction `s - t` is exact, so that the corrected
sum `s + e` then moves from `s` exactly to `s + y`.

This file defines the algorithm and analyses one step with rounding to nearest, any tie rule and
gradual underflow, for a running sum `s` in the format.

* If `s - t` is a number, the step is error-free: the new corrected sum is `s + y`. In radix two
  or three this holds when `y = 0` or the exponent of `y` is at most that of `s`, as for
  Fast2Sum.
* In every radix, if `|s + y|` does not exceed the largest finite number, the new corrected sum
  differs from `s + y` by at most `(1 + 2u)` times the rounding error `|t - (s + y)|`, and the new
  correction is at most `2 (1 + u)` times that error, where `u` is the unit roundoff.
* The four operations of a step stay in range as soon as the first three do.

For one or two terms in the format the algorithm returns the correctly rounded sum.

## Main definitions

* `TauCeti.kahanStep`: one step `(s, e) ↦ (t, ∘(∘(s - t) + y))`.
* `TauCeti.kahanStepArgs`: the four exact results that a step rounds.
* `TauCeti.kahanSum`: Kahan's compensated sum of a list.

## Main results

* `TauCeti.FloatingPointFormat.IsRoundToNearest.kahanSum_mem_numbers`: the computed sum is a
  number of the format.
* `TauCeti.FloatingPointFormat.kahanStep_add_of_sub_mem_numbers`: an exact subtraction makes the
  step error-free.
* `TauCeti.FloatingPointFormat.kahanStep_add_of_radix_le_three`: the Fast2Sum regime.
* `TauCeti.FloatingPointFormat.abs_kahanStep_add_sub_le_abs_round_sub_add`,
  `TauCeti.FloatingPointFormat.abs_kahanStep_add_sub_le` and
  `TauCeti.FloatingPointFormat.abs_kahanStep_snd_le`: the step in every radix.
* `TauCeti.FloatingPointFormat.IsRoundToNearest.kahanStepArgs_bounded_iff`: three range checks
  suffice for a step.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, SIAM, 1996, Algorithm 4.2,
  p. 93.
* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser, 2018,
  Algorithm 5.6, p. 179, which carries the correction with the opposite sign.
* D. E. Knuth, *The Art of Computer Programming*, Vol. 2, *Seminumerical Algorithms*, 3rd ed.,
  Addison-Wesley, 1998, §4.2.2.
-/

public section

namespace TauCeti

/-! ### The algorithm -/

/-- One step of Kahan's compensated summation on the state `p = (s, e)` of running sum and
correction: `y = ∘(x + e)`, `t = ∘(s + y)`, and the new state is `(t, ∘(∘(s - t) + y))`. -/
def kahanStep (rnd : ℝ → ℝ) (p : ℝ × ℝ) (x : ℝ) : ℝ × ℝ :=
  let y := rnd (x + p.2)
  let t := rnd (p.1 + y)
  (t, rnd (rnd (p.1 - t) + y))

/-- The defining formula of `kahanStep`. -/
theorem kahanStep_def (rnd : ℝ → ℝ) (p : ℝ × ℝ) (x : ℝ) :
    kahanStep rnd p x =
      (rnd (p.1 + rnd (x + p.2)),
        rnd (rnd (p.1 - rnd (p.1 + rnd (x + p.2))) + rnd (x + p.2))) :=
  (rfl)

/-- The running sum after a step is the rounded sum of the old one and the corrected term. -/
@[simp, grind =]
theorem kahanStep_fst (rnd : ℝ → ℝ) (p : ℝ × ℝ) (x : ℝ) :
    (kahanStep rnd p x).1 = rnd (p.1 + rnd (x + p.2)) :=
  (rfl)

/-- The correction after a step. -/
@[simp, grind =]
theorem kahanStep_snd (rnd : ℝ → ℝ) (p : ℝ × ℝ) (x : ℝ) :
    (kahanStep rnd p x).2 =
      rnd (rnd (p.1 - rnd (p.1 + rnd (x + p.2))) + rnd (x + p.2)) :=
  (rfl)

/-- The four exact results that a step of Kahan's summation rounds, in evaluation order:
`x + e`, `s + y`, `s - t` and `∘(s - t) + y`. -/
def kahanStepArgs (rnd : ℝ → ℝ) (p : ℝ × ℝ) (x : ℝ) : List ℝ :=
  let y := rnd (x + p.2)
  let t := rnd (p.1 + y)
  [x + p.2, p.1 + y, p.1 - t, rnd (p.1 - t) + y]

/-- The defining formula of `kahanStepArgs`. -/
theorem kahanStepArgs_def (rnd : ℝ → ℝ) (p : ℝ × ℝ) (x : ℝ) :
    kahanStepArgs rnd p x =
      [x + p.2, p.1 + rnd (x + p.2), p.1 - rnd (p.1 + rnd (x + p.2)),
        rnd (p.1 - rnd (p.1 + rnd (x + p.2))) + rnd (x + p.2)] :=
  (rfl)

/-- The exact results rounded by a step, one by one. -/
@[simp]
theorem mem_kahanStepArgs_iff {rnd : ℝ → ℝ} {p : ℝ × ℝ} {x z : ℝ} :
    z ∈ kahanStepArgs rnd p x ↔
      z = x + p.2 ∨ z = p.1 + rnd (x + p.2) ∨ z = p.1 - rnd (p.1 + rnd (x + p.2)) ∨
        z = rnd (p.1 - rnd (p.1 + rnd (x + p.2))) + rnd (x + p.2) := by
  simp only [kahanStepArgs_def, List.mem_cons, List.not_mem_nil, or_false]

/-- Kahan's compensated sum of a list: the running sum after folding `kahanStep` over the list
from the state `(0, 0)`. -/
def kahanSum (rnd : ℝ → ℝ) (xs : List ℝ) : ℝ :=
  (xs.foldl (kahanStep rnd) (0, 0)).1

/-- The defining formula of `kahanSum`. -/
theorem kahanSum_def (rnd : ℝ → ℝ) (xs : List ℝ) :
    kahanSum rnd xs = (xs.foldl (kahanStep rnd) (0, 0)).1 :=
  (rfl)

/-- The compensated sum of the empty list is `0`. -/
@[simp, grind =]
theorem kahanSum_nil (rnd : ℝ → ℝ) : kahanSum rnd [] = 0 :=
  (rfl)

/-- Appending a term performs one more step on the state reached by the list. -/
theorem kahanSum_append_singleton (rnd : ℝ → ℝ) (xs : List ℝ) (x : ℝ) :
    kahanSum rnd (xs ++ [x]) = (kahanStep rnd (xs.foldl (kahanStep rnd) (0, 0)) x).1 := by
  rw [kahanSum_def, List.foldl_append, List.foldl_cons, List.foldl_nil]

namespace FloatingPointFormat

variable {F : FloatingPointFormat} {rnd : ℝ → ℝ}

/-! ### The first steps -/

namespace IsRoundToNearest

/-- From the zero state, a step loads a number exactly, with zero correction. -/
theorem kahanStep_zero (h : F.IsRoundToNearest rnd) {x : ℝ} (hx : x ∈ F.numbers) :
    kahanStep rnd (0, 0) x = (x, 0) := by
  have hneg : rnd (-x) = -x := h.eq_of_mem (F.neg_mem_numbers_iff.2 hx)
  ext <;> simp [h.eq_of_mem hx, hneg, h.eq_of_mem F.zero_mem_numbers]

/-- Kahan's sum of a list headed by a number `x` folds the remaining terms from the state
`(x, 0)`. -/
theorem kahanSum_cons (h : F.IsRoundToNearest rnd) {x : ℝ} (hx : x ∈ F.numbers)
    (xs : List ℝ) : kahanSum rnd (x :: xs) = (xs.foldl (kahanStep rnd) (x, 0)).1 := by
  rw [kahanSum_def, List.foldl_cons, h.kahanStep_zero hx]

/-- Kahan's sum of a single number is that number. -/
theorem kahanSum_singleton (h : F.IsRoundToNearest rnd) {x : ℝ} (hx : x ∈ F.numbers) :
    kahanSum rnd [x] = x := by
  rw [h.kahanSum_cons hx, List.foldl_nil]

/-- Kahan's sum of two numbers is their correctly rounded sum. -/
theorem kahanSum_pair (h : F.IsRoundToNearest rnd) {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ F.numbers)
    (hx₂ : x₂ ∈ F.numbers) : kahanSum rnd [x₁, x₂] = rnd (x₁ + x₂) := by
  rw [h.kahanSum_cons hx₁, List.foldl_cons, List.foldl_nil, kahanStep_fst, add_zero,
    h.eq_of_mem hx₂]

/-- Kahan's sum of a list of reals is a number of the format. -/
theorem kahanSum_mem_numbers (h : F.IsRoundToNearest rnd) (xs : List ℝ) :
    kahanSum rnd xs ∈ F.numbers := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x _ =>
    rw [kahanSum_append_singleton, kahanStep_fst]
    exact h.mem_numbers _

end IsRoundToNearest

/-! ### One step -/

/-- **An exact subtraction makes a Kahan step error-free.** If the running sum `s` is a number and
the subtraction `s - t` of the new running sum is exact, the correction recovers the rounding
error of `t = ∘(s + y)`: the new corrected sum is `s + y`, with `y = ∘(x + e)`. -/
theorem kahanStep_add_of_sub_mem_numbers (h : F.IsRoundToNearest rnd) {p : ℝ × ℝ} {x : ℝ}
    (hs : p.1 ∈ F.numbers) (hsub : p.1 - (kahanStep rnd p x).1 ∈ F.numbers) :
    (kahanStep rnd p x).1 + (kahanStep rnd p x).2 = p.1 + rnd (x + p.2) := by
  rw [kahanStep_fst] at hsub
  have herr := h.add_sub_mem_numbers hs (h.mem_numbers (x + p.2))
  rw [kahanStep_fst, kahanStep_snd, h.eq_of_mem hsub,
    show p.1 - rnd (p.1 + rnd (x + p.2)) + rnd (x + p.2) =
      p.1 + rnd (x + p.2) - rnd (p.1 + rnd (x + p.2)) by ring,
    h.eq_of_mem herr]
  ring

/-- **The Fast2Sum regime of a Kahan step.** In radix two or three, if the running sum `s` is a
number and the corrected term `y = ∘(x + e)` is zero or has exponent at most that of `s`, the
step is error-free: the new corrected sum is `s + y`. -/
theorem kahanStep_add_of_radix_le_three (h : F.IsRoundToNearest rnd) (hβ : F.radix ≤ 3)
    {p : ℝ × ℝ} {x : ℝ} (hs : p.1 ∈ F.numbers)
    (he : rnd (x + p.2) = 0 ∨ F.exponent (rnd (x + p.2)) ≤ F.exponent p.1) :
    (kahanStep rnd p x).1 + (kahanStep rnd p x).2 = p.1 + rnd (x + p.2) := by
  refine kahanStep_add_of_sub_mem_numbers h hs ?_
  have hd := h.round_add_sub_mem_numbers hβ hs (h.mem_numbers (x + p.2)) (.inr he)
  rw [kahanStep_fst, ← neg_sub, F.neg_mem_numbers_iff]
  exact hd

-- The bounds behind a step in every radix: for `y = ∘(x + e)`, `t = ∘(s + y)` and
-- `c = ∘(s - t)`, the value `c` misses `s - t` by at most the rounding error of `t` and `-y` by at
-- most twice it, which keeps `c + y` in range, so `∘(c + y)` has relative error at most `u`.
private theorem kahanStep_bounds (h : F.IsRoundToNearest rnd) {s y : ℝ} (hs : s ∈ F.numbers)
    (hy : y ∈ F.numbers) (hΩ : |s + y| ≤ F.maxFinite) :
    |rnd (s - rnd (s + y)) - (s - rnd (s + y))| ≤ |rnd (s + y) - (s + y)| ∧
      |rnd (s - rnd (s + y)) + y| ≤ 2 * |rnd (s + y) - (s + y)| ∧
      |rnd (rnd (s - rnd (s + y)) + y) - (rnd (s - rnd (s + y)) + y)| ≤
        F.unitRoundoff .nearest * |rnd (s - rnd (s + y)) + y| ∧
      |rnd (s - rnd (s + y)) + y| ≤ F.maxFinite := by
  have hτ := (h.hasRelativeError_add hs hy hΩ).1.abs_sub_le
  have hcy := h.abs_sub_le_two_mul (F.neg_mem_numbers_iff.2 hy) (s - rnd (s + y))
  rw [show -y - (s - rnd (s + y)) = rnd (s + y) - (s + y) by ring, abs_sub_comm (-y),
    sub_neg_eq_add] at hcy
  have hu := F.unitRoundoff_nearest_le_one_div_four
  have hΩ' := mul_le_mul_of_nonneg_right hu (abs_nonneg (s + y))
  have hcyΩ : |rnd (s - rnd (s + y)) + y| ≤ F.maxFinite := by
    linarith [(abs_nonneg (s + y)).trans hΩ]
  exact ⟨h.abs_round_sub_round_add_sub_le s hy, hcy,
    (h.hasRelativeError_add (h.mem_numbers _) hy hcyΩ).1.abs_sub_le, hcyΩ⟩

/-- **The two errors of a Kahan step.** If the running sum `s` is a number and `|s + y|` does not
exceed the largest finite number, where `y = ∘(x + e)`, the new corrected sum differs from `s + y`
by at most the rounding error of the subtraction `s - t` plus `2u` times the rounding error of the
new running sum `t = ∘(s + y)`. -/
theorem abs_kahanStep_add_sub_le_abs_round_sub_add (h : F.IsRoundToNearest rnd) {p : ℝ × ℝ}
    {x : ℝ} (hs : p.1 ∈ F.numbers) (hΩ : |p.1 + rnd (x + p.2)| ≤ F.maxFinite) :
    |(kahanStep rnd p x).1 + (kahanStep rnd p x).2 - (p.1 + rnd (x + p.2))| ≤
      |rnd (p.1 - (kahanStep rnd p x).1) - (p.1 - (kahanStep rnd p x).1)| +
        2 * F.unitRoundoff .nearest * |(kahanStep rnd p x).1 - (p.1 + rnd (x + p.2))| := by
  rw [kahanStep_fst, kahanStep_snd]
  obtain ⟨-, hcy, hd, -⟩ := kahanStep_bounds h hs (h.mem_numbers (x + p.2)) hΩ
  set y := rnd (x + p.2)
  set t := rnd (p.1 + y)
  set c := rnd (p.1 - t)
  have hu := (F.unitRoundoff_pos .nearest).le
  have hid : t + rnd (c + y) - (p.1 + y) = (c - (p.1 - t)) + (rnd (c + y) - (c + y)) := by ring
  rw [hid]
  calc |(c - (p.1 - t)) + (rnd (c + y) - (c + y))|
      ≤ |c - (p.1 - t)| + F.unitRoundoff .nearest * |c + y| :=
        (abs_add_le _ _).trans (by gcongr)
    _ ≤ |c - (p.1 - t)| + F.unitRoundoff .nearest * (2 * |t - (p.1 + y)|) := by gcongr
    _ = |c - (p.1 - t)| + 2 * F.unitRoundoff .nearest * |t - (p.1 + y)| := by ring

/-- **A Kahan step in every radix.** If the running sum `s` is a number and `|s + y|` does not
exceed the largest finite number, where `y = ∘(x + e)`, the new corrected sum differs from `s + y`
by at most `(1 + 2u)` times the rounding error of the new running sum `t = ∘(s + y)`. -/
theorem abs_kahanStep_add_sub_le (h : F.IsRoundToNearest rnd) {p : ℝ × ℝ} {x : ℝ}
    (hs : p.1 ∈ F.numbers) (hΩ : |p.1 + rnd (x + p.2)| ≤ F.maxFinite) :
    |(kahanStep rnd p x).1 + (kahanStep rnd p x).2 - (p.1 + rnd (x + p.2))| ≤
      (1 + 2 * F.unitRoundoff .nearest) *
        |(kahanStep rnd p x).1 - (p.1 + rnd (x + p.2))| := by
  have hstep := abs_kahanStep_add_sub_le_abs_round_sub_add h hs hΩ
  have hc := h.abs_round_sub_round_add_sub_le p.1 (h.mem_numbers (x + p.2))
  rw [← kahanStep_fst rnd p x] at hc
  linarith

/-- **The correction after a Kahan step is small.** Under the hypotheses of
`abs_kahanStep_add_sub_le`, the new correction is at most `2 (1 + u)` times the rounding error of
the new running sum `t = ∘(s + y)`. -/
theorem abs_kahanStep_snd_le (h : F.IsRoundToNearest rnd) {p : ℝ × ℝ} {x : ℝ}
    (hs : p.1 ∈ F.numbers) (hΩ : |p.1 + rnd (x + p.2)| ≤ F.maxFinite) :
    |(kahanStep rnd p x).2| ≤
      2 * (1 + F.unitRoundoff .nearest) * |(kahanStep rnd p x).1 - (p.1 + rnd (x + p.2))| := by
  rw [kahanStep_fst, kahanStep_snd]
  have hy := h.mem_numbers (x + p.2)
  obtain ⟨-, hcy, hd, -⟩ := kahanStep_bounds h hs hy hΩ
  set y := rnd (x + p.2)
  set t := rnd (p.1 + y)
  set c := rnd (p.1 - t)
  have hu := (F.unitRoundoff_pos .nearest).le
  calc |rnd (c + y)| ≤ |rnd (c + y) - (c + y)| + |c + y| := by
        simpa using abs_add_le (rnd (c + y) - (c + y)) (c + y)
    _ ≤ (1 + F.unitRoundoff .nearest) * |c + y| := by linarith
    _ ≤ (1 + F.unitRoundoff .nearest) * (2 * |t - (p.1 + y)|) := by gcongr
    _ = 2 * (1 + F.unitRoundoff .nearest) * |t - (p.1 + y)| := by ring

/-- For rounding to nearest and a running sum `s` in the format, the four operations of a Kahan
step stay in range exactly when the first three do: the last one, `∘(s - t) + y`, is at most twice
the rounding error of `t = ∘(s + y)`. -/
theorem IsRoundToNearest.kahanStepArgs_bounded_iff (h : F.IsRoundToNearest rnd) {p : ℝ × ℝ}
    {x : ℝ} (hs : p.1 ∈ F.numbers) :
    (∀ z ∈ kahanStepArgs rnd p x, |z| ≤ F.maxFinite) ↔
      |x + p.2| ≤ F.maxFinite ∧ |p.1 + rnd (x + p.2)| ≤ F.maxFinite ∧
        |p.1 - rnd (p.1 + rnd (x + p.2))| ≤ F.maxFinite := by
  simp only [kahanStepArgs_def, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  refine ⟨fun ⟨h₁, h₂, h₃, _⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃, ?_⟩⟩
  exact (kahanStep_bounds h hs (h.mem_numbers (x + p.2)) h₂).2.2.2

end FloatingPointFormat

end TauCeti
