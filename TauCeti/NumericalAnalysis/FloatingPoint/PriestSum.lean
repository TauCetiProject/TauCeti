/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.FastTwoSum
import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.StandardModel

/-!
# Priest's doubly compensated summation

Priest's doubly compensated summation adds the terms `x₀, x₁, …` of a list, meant to be sorted
by decreasing magnitude. Like Kahan's compensated summation it carries beside the running sum
`s` a correction `c`, but it computes its corrections with Fast2Sum (`TauCeti.fastTwoSum`),
which recovers the rounding error of an addition when its first subtraction is exact, and it
renormalizes the pair `(s, c)` at every step. From `(s, c) = (x₀, 0)`, each term `x` is
processed by

  `y = ∘(c + x)`, `w = ∘(x - ∘(y - c))`, `t = ∘(y + s)`, `v = ∘(y - ∘(t - s))`,
  `z = ∘(w + v)`, `s' = ∘(t + z)`, `c' = ∘(z - ∘(s' - t))`,

and the result is the final `s`. A step is three Fast2Sums and one rounded addition: `(y, w)` is
Fast2Sum of `c` and `x`, `(t, v)` is Fast2Sum of `s` and `y`, and the new state `(s', c')` is
Fast2Sum of `t` and `z = ∘(w + v)`.

This file defines the algorithm and analyses one step with rounding to nearest, any tie rule and
gradual underflow. Throughout, the running sum `s`, the correction `c` and the term `x` are
assumed to be numbers of the format.

* If the first subtraction of each of the three Fast2Sums is exact, the step moves the corrected
  sum `s + c` to `s + c + x` up to the single rounding error of `z = ∘(w + v)`, which is at most
  `u |w + v|` for the unit roundoff `u` when `w + v` does not overflow. In radix two or three the
  subtractions are exact when each Fast2Sum has a zero operand or meets the exponent condition of
  `fastTwoSum_add`.
* From a zero correction, a step whose Fast2Sum of `s` and `x` is exact is that Fast2Sum. In
  radix two or three the algorithm therefore returns the correctly rounded sum of two terms
  sorted by decreasing magnitude.

## Main definitions

* `TauCeti.priestStep`: one step of the algorithm on the state `(s, c)`.
* `TauCeti.priestStepArgs`: the ten exact results that a step rounds.
* `TauCeti.priestSum`: Priest's doubly compensated sum of `x₀ :: xs`.

## Main results

* `TauCeti.priestStep_eq_fastTwoSum`: a step is three Fast2Sums and one rounded addition.
* `TauCeti.FloatingPointFormat.priestStep_add_of_sub_mem_numbers` and
  `TauCeti.FloatingPointFormat.abs_priestStep_add_sub_le`: a step with exact Fast2Sums.
* `TauCeti.FloatingPointFormat.priestStep_add_of_radix_le_three`: the same in radix two or
  three, under exponent conditions.
* `TauCeti.FloatingPointFormat.priestStep_eq_fastTwoSum_of_snd_eq_zero` and
  `TauCeti.FloatingPointFormat.priestSum_pair`: the first step.

## References

* D. M. Priest, *On Properties of Floating Point Arithmetics: Numerical Stability and the Cost of
  Accurate Computations*, PhD thesis, University of California at Berkeley, 1992.
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, SIAM, 1996, Algorithm 4.3,
  pp. 96–97.
* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser, 2018,
  Algorithm 5.8, p. 180.
-/

public section

namespace TauCeti

/-! ### The algorithm -/

/-- One step of Priest's doubly compensated summation on the state `p = (s, c)` of running sum
and correction: `y = ∘(c + x)`, `w = ∘(x - ∘(y - c))`, `t = ∘(y + s)`, `v = ∘(y - ∘(t - s))`,
`z = ∘(w + v)`, and the new state is `(s', ∘(z - ∘(s' - t)))` with `s' = ∘(t + z)`. -/
def priestStep (rnd : ℝ → ℝ) (p : ℝ × ℝ) (x : ℝ) : ℝ × ℝ :=
  let y := rnd (p.2 + x)
  let w := rnd (x - rnd (y - p.2))
  let t := rnd (y + p.1)
  let v := rnd (y - rnd (t - p.1))
  let z := rnd (w + v)
  let s := rnd (t + z)
  (s, rnd (z - rnd (s - t)))

/-- The running sum after a step: `s' = ∘(t + z)`. -/
@[simp, grind =]
theorem priestStep_fst (rnd : ℝ → ℝ) (p : ℝ × ℝ) (x : ℝ) :
    (priestStep rnd p x).1 =
      let y := rnd (p.2 + x)
      let w := rnd (x - rnd (y - p.2))
      let t := rnd (y + p.1)
      let v := rnd (y - rnd (t - p.1))
      let z := rnd (w + v)
      rnd (t + z) :=
  (rfl)

/-- The correction after a step: `c' = ∘(z - ∘(s' - t))`. -/
@[simp, grind =]
theorem priestStep_snd (rnd : ℝ → ℝ) (p : ℝ × ℝ) (x : ℝ) :
    (priestStep rnd p x).2 =
      let y := rnd (p.2 + x)
      let w := rnd (x - rnd (y - p.2))
      let t := rnd (y + p.1)
      let v := rnd (y - rnd (t - p.1))
      let z := rnd (w + v)
      let s := rnd (t + z)
      rnd (z - rnd (s - t)) :=
  (rfl)

/-- The defining formula of `priestStep`. -/
theorem priestStep_def (rnd : ℝ → ℝ) (p : ℝ × ℝ) (x : ℝ) :
    priestStep rnd p x =
      let y := rnd (p.2 + x)
      let w := rnd (x - rnd (y - p.2))
      let t := rnd (y + p.1)
      let v := rnd (y - rnd (t - p.1))
      let z := rnd (w + v)
      let s := rnd (t + z)
      (s, rnd (z - rnd (s - t))) :=
  (rfl)

/-- **A Priest step is three Fast2Sums and one rounded addition.** With `(y, w)` Fast2Sum of the
correction `c` and the term `x`, and `(t, v)` Fast2Sum of the running sum `s` and `y`, the new
state is Fast2Sum of `t` and `∘(w + v)`. -/
theorem priestStep_eq_fastTwoSum (rnd : ℝ → ℝ) (p : ℝ × ℝ) (x : ℝ) :
    priestStep rnd p x =
      let q := fastTwoSum rnd p.2 x
      let r := fastTwoSum rnd p.1 q.1
      fastTwoSum rnd r.1 (rnd (q.2 + r.2)) := by
  ext <;> simp only [priestStep_def, fastTwoSum_fst, fastTwoSum_snd, add_comm _ p.1]

/-- The ten exact results that a step of Priest's algorithm rounds, in evaluation order:
`c + x`, `y - c`, `x - ∘(y - c)`, `y + s`, `t - s`, `y - ∘(t - s)`, `w + v`, `t + z`, `s' - t`
and `z - ∘(s' - t)`. -/
def priestStepArgs (rnd : ℝ → ℝ) (p : ℝ × ℝ) (x : ℝ) : List ℝ :=
  let y := rnd (p.2 + x)
  let w := rnd (x - rnd (y - p.2))
  let t := rnd (y + p.1)
  let v := rnd (y - rnd (t - p.1))
  let z := rnd (w + v)
  let s := rnd (t + z)
  [p.2 + x, y - p.2, x - rnd (y - p.2), y + p.1, t - p.1, y - rnd (t - p.1), w + v, t + z,
    s - t, z - rnd (s - t)]

/-- The defining formula of `priestStepArgs`. -/
theorem priestStepArgs_def (rnd : ℝ → ℝ) (p : ℝ × ℝ) (x : ℝ) :
    priestStepArgs rnd p x =
      let y := rnd (p.2 + x)
      let w := rnd (x - rnd (y - p.2))
      let t := rnd (y + p.1)
      let v := rnd (y - rnd (t - p.1))
      let z := rnd (w + v)
      let s := rnd (t + z)
      [p.2 + x, y - p.2, x - rnd (y - p.2), y + p.1, t - p.1, y - rnd (t - p.1), w + v, t + z,
        s - t, z - rnd (s - t)] :=
  (rfl)

/-- The exact results rounded by a step, one by one. -/
@[simp]
theorem mem_priestStepArgs_iff {rnd : ℝ → ℝ} {p : ℝ × ℝ} {x a : ℝ} :
    a ∈ priestStepArgs rnd p x ↔
      let y := rnd (p.2 + x)
      let w := rnd (x - rnd (y - p.2))
      let t := rnd (y + p.1)
      let v := rnd (y - rnd (t - p.1))
      let z := rnd (w + v)
      let s := rnd (t + z)
      a = p.2 + x ∨ a = y - p.2 ∨ a = x - rnd (y - p.2) ∨ a = y + p.1 ∨ a = t - p.1 ∨
        a = y - rnd (t - p.1) ∨ a = w + v ∨ a = t + z ∨ a = s - t ∨ a = z - rnd (s - t) := by
  simp only [priestStepArgs_def, List.mem_cons, List.not_mem_nil, or_false]

/-- Priest's doubly compensated sum of `x₀ :: xs`: the running sum after folding `priestStep`
over `xs` from the state `(x₀, 0)`. -/
def priestSum (rnd : ℝ → ℝ) (x₀ : ℝ) (xs : List ℝ) : ℝ :=
  (xs.foldl (priestStep rnd) (x₀, 0)).1

/-- The defining formula of `priestSum`. -/
theorem priestSum_def (rnd : ℝ → ℝ) (x₀ : ℝ) (xs : List ℝ) :
    priestSum rnd x₀ xs = (xs.foldl (priestStep rnd) (x₀, 0)).1 :=
  (rfl)

/-- The doubly compensated sum of a single term is that term, unrounded. -/
@[simp, grind =]
theorem priestSum_nil (rnd : ℝ → ℝ) (x₀ : ℝ) : priestSum rnd x₀ [] = x₀ :=
  (rfl)

/-- For a nonempty tail the remaining fold starts at the state after the first step. -/
theorem priestSum_cons (rnd : ℝ → ℝ) (x₀ x : ℝ) (xs : List ℝ) :
    priestSum rnd x₀ (x :: xs) = (xs.foldl (priestStep rnd) (priestStep rnd (x₀, 0) x)).1 :=
  (rfl)

/-- Appending a term performs one more step on the state reached by the list. -/
theorem priestSum_append_singleton (rnd : ℝ → ℝ) (x₀ : ℝ) (xs : List ℝ) (x : ℝ) :
    priestSum rnd x₀ (xs ++ [x]) = (priestStep rnd (xs.foldl (priestStep rnd) (x₀, 0)) x).1 := by
  rw [priestSum_def, List.foldl_append, List.foldl_cons, List.foldl_nil]

namespace FloatingPointFormat

variable {F : FloatingPointFormat} {rnd : ℝ → ℝ}

/-! ### One step -/

/-- **A Priest step whose three Fast2Sums are exact.** Let the running sum `s`, the correction
`c` and the term `x` be numbers, let `(y, w)` be Fast2Sum of `c` and `x`, and `(t, v)` Fast2Sum
of `s` and `y`. If the subtractions `y - c`, `t - s` and `s' - t` are exact, where `s'` is the new
running sum, then the new corrected sum `s' + c'` is `s + c + x` plus the rounding error of
`∘(w + v)`. -/
theorem priestStep_add_of_sub_mem_numbers (h : F.IsRoundToNearest rnd) {p : ℝ × ℝ}
    {x y w t v : ℝ} (hs : p.1 ∈ F.numbers) (hc : p.2 ∈ F.numbers) (hx : x ∈ F.numbers)
    (hyw : fastTwoSum rnd p.2 x = (y, w)) (htv : fastTwoSum rnd p.1 y = (t, v))
    (hsub₁ : y - p.2 ∈ F.numbers) (hsub₂ : t - p.1 ∈ F.numbers)
    (hsub₃ : (priestStep rnd p x).1 - t ∈ F.numbers) :
    (priestStep rnd p x).1 + (priestStep rnd p x).2 = p.1 + p.2 + x + (rnd (w + v) - (w + v)) := by
  have hstep : priestStep rnd p x = fastTwoSum rnd t (rnd (w + v)) := by
    rw [priestStep_eq_fastTwoSum, hyw]
    dsimp only
    rw [htv]
  have hy : rnd (p.2 + x) = y := by simpa using congrArg Prod.fst hyw
  have ht : rnd (p.1 + y) = t := by simpa using congrArg Prod.fst htv
  have e₁ := fastTwoSum_add_of_sub_mem_numbers h hc hx (hy ▸ hsub₁)
  have e₂ := fastTwoSum_add_of_sub_mem_numbers h hs (hy ▸ h.mem_numbers _) (ht ▸ hsub₂)
  rw [hstep] at hsub₃ ⊢
  rw [fastTwoSum_fst] at hsub₃
  rw [fastTwoSum_add_of_sub_mem_numbers h (ht ▸ h.mem_numbers _) (h.mem_numbers _) hsub₃]
  rw [hyw] at e₁
  rw [htv] at e₂
  dsimp only at e₁ e₂
  linarith

/-- **The error of a Priest step with exact Fast2Sums.** Under the hypotheses of
`priestStep_add_of_sub_mem_numbers`, if `|w + v|` does not exceed the largest finite number, the
new corrected sum `s' + c'` differs from `s + c + x` by at most `u |w + v|`, where `u` is the unit
roundoff. -/
theorem abs_priestStep_add_sub_le (h : F.IsRoundToNearest rnd) {p : ℝ × ℝ}
    {x y w t v : ℝ} (hs : p.1 ∈ F.numbers) (hc : p.2 ∈ F.numbers) (hx : x ∈ F.numbers)
    (hyw : fastTwoSum rnd p.2 x = (y, w)) (htv : fastTwoSum rnd p.1 y = (t, v))
    (hsub₁ : y - p.2 ∈ F.numbers) (hsub₂ : t - p.1 ∈ F.numbers)
    (hsub₃ : (priestStep rnd p x).1 - t ∈ F.numbers) (hΩ : |w + v| ≤ F.maxFinite) :
    |(priestStep rnd p x).1 + (priestStep rnd p x).2 - (p.1 + p.2 + x)| ≤
      F.unitRoundoff .nearest * |w + v| := by
  have hw : rnd (x - rnd (rnd (p.2 + x) - p.2)) = w := by simpa using congrArg Prod.snd hyw
  have hv : rnd (y - rnd (rnd (p.1 + y) - p.1)) = v := by simpa using congrArg Prod.snd htv
  rw [priestStep_add_of_sub_mem_numbers h hs hc hx hyw htv hsub₁ hsub₂ hsub₃, add_sub_cancel_left]
  exact (h.hasRelativeError_add (hw ▸ h.mem_numbers _) (hv ▸ h.mem_numbers _) hΩ).1.abs_sub_le

/-- **A Priest step in radix two or three.** Let the running sum `s`, the correction `c` and the
term `x` be numbers, let `(y, w)` be Fast2Sum of `c` and `x`, and `(t, v)` Fast2Sum of `s` and
`y`. If each of the three Fast2Sums meets its exponent condition (`c = 0`, `x = 0` or the exponent
of `x` is at most that of `c`; `s = 0`, `y = 0` or the exponent of `y` is at most that of `s`;
`t = 0`, `∘(w + v) = 0` or its exponent is at most that of `t`), then the new corrected sum
`s' + c'` is `s + c + x` plus the rounding error of `∘(w + v)`. -/
theorem priestStep_add_of_radix_le_three (h : F.IsRoundToNearest rnd) (hβ : F.radix ≤ 3)
    {p : ℝ × ℝ} {x y w t v : ℝ} (hs : p.1 ∈ F.numbers) (hc : p.2 ∈ F.numbers)
    (hx : x ∈ F.numbers) (hyw : fastTwoSum rnd p.2 x = (y, w))
    (htv : fastTwoSum rnd p.1 y = (t, v))
    (he₁ : p.2 = 0 ∨ x = 0 ∨ F.exponent x ≤ F.exponent p.2)
    (he₂ : p.1 = 0 ∨ y = 0 ∨ F.exponent y ≤ F.exponent p.1)
    (he₃ : t = 0 ∨ rnd (w + v) = 0 ∨ F.exponent (rnd (w + v)) ≤ F.exponent t) :
    (priestStep rnd p x).1 + (priestStep rnd p x).2 = p.1 + p.2 + x + (rnd (w + v) - (w + v)) := by
  have hy : rnd (p.2 + x) = y := by simpa using congrArg Prod.fst hyw
  have ht : rnd (p.1 + y) = t := by simpa using congrArg Prod.fst htv
  have hym : y ∈ F.numbers := hy ▸ h.mem_numbers _
  have htm : t ∈ F.numbers := ht ▸ h.mem_numbers _
  refine priestStep_add_of_sub_mem_numbers h hs hc hx hyw htv ?_ ?_ ?_
  · rcases he₁ with hc0 | he₁
    · rwa [hc0, sub_zero]
    · exact hy ▸ h.round_add_sub_mem_numbers hβ hc hx he₁
  · rcases he₂ with hs0 | he₂
    · rwa [hs0, sub_zero]
    · exact ht ▸ h.round_add_sub_mem_numbers hβ hs hym he₂
  · have hstep : (priestStep rnd p x).1 = rnd (t + rnd (w + v)) := by
      rw [priestStep_eq_fastTwoSum, hyw]
      dsimp only
      rw [htv, fastTwoSum_fst]
    rw [hstep]
    rcases he₃ with ht0 | he₃
    · rw [ht0, sub_zero]
      exact h.mem_numbers _
    · exact h.round_add_sub_mem_numbers hβ htm (h.mem_numbers _) he₃

/-! ### The first step -/

/-- **A Priest step from a zero correction** is Fast2Sum of the running sum `s` and the term `x`,
for numbers `s` and `x` such that the first subtraction `∘(s + x) - s` of that Fast2Sum is
exact. -/
theorem priestStep_eq_fastTwoSum_of_snd_eq_zero (h : F.IsRoundToNearest rnd) {p : ℝ × ℝ}
    {x : ℝ} (hp : p.2 = 0) (hs : p.1 ∈ F.numbers) (hx : x ∈ F.numbers)
    (hsub : rnd (p.1 + x) - p.1 ∈ F.numbers) :
    priestStep rnd p x = fastTwoSum rnd p.1 x := by
  have h0 : rnd 0 = 0 := h.eq_of_mem F.zero_mem_numbers
  have hq : fastTwoSum rnd p.2 x = (x, 0) := by
    rw [hp]
    ext <;> simp [h.eq_of_mem hx, h0]
  have hexact := fastTwoSum_add_of_sub_mem_numbers h hs hx hsub
  rw [priestStep_eq_fastTwoSum, hq]
  dsimp only
  set q := fastTwoSum rnd p.1 x
  have hv : rnd q.2 = q.2 := by
    rw [fastTwoSum_snd]
    exact h.eq_of_mem (h.mem_numbers _)
  have ht : rnd (q.1 + q.2) = q.1 := by rw [hexact, fastTwoSum_fst]
  rw [zero_add, hv]
  ext
  · rw [fastTwoSum_fst, ht]
  · rw [fastTwoSum_snd, ht, sub_self, h0, sub_zero, hv]

/-- **Priest's sum of two sorted terms.** In radix two or three, for numbers `x₀` and `x₁` with
`|x₁| ≤ |x₀|`, Priest's doubly compensated sum of `[x₀, x₁]` is their correctly rounded sum. -/
theorem priestSum_pair (h : F.IsRoundToNearest rnd) (hβ : F.radix ≤ 3) {x₀ x₁ : ℝ}
    (hx₀ : x₀ ∈ F.numbers) (hx₁ : x₁ ∈ F.numbers) (hle : |x₁| ≤ |x₀|) :
    priestSum rnd x₀ [x₁] = rnd (x₀ + x₁) := by
  have he : x₁ = 0 ∨ F.exponent x₁ ≤ F.exponent x₀ := by
    rcases eq_or_ne x₁ 0 with h0 | h0
    · exact .inl h0
    · exact .inr (exponent_mono h0 hle)
  rw [priestSum_cons, List.foldl_nil,
    priestStep_eq_fastTwoSum_of_snd_eq_zero h rfl hx₀ hx₁
      (h.round_add_sub_mem_numbers hβ hx₀ hx₁ he), fastTwoSum_fst]

end FloatingPointFormat

end TauCeti
