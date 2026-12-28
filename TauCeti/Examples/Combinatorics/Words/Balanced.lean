/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.Combinatorics.Words.Balanced

import TauCeti.Computability.AutomaticSequence.ThueMorse
import TauCeti.Dynamics.Rotation.Orbit

/-!
# Examples of balanced words

The Fibonacci word, the lower mechanical word of slope and intercept `2 - φ` with `φ` the golden
ratio, is balanced and not eventually periodic.

The other examples show that no hypothesis can be dropped from the characterisation of the Sturmian
words as the balanced binary words that are not eventually periodic. The word `0100000…` is binary
and balanced, but eventually periodic. The words with letters `5` and `6` obtained by adding `5` to
a Sturmian word are balanced and not eventually periodic. The Thue–Morse word and the word
`0110111011110…` are binary and not eventually periodic, but not balanced, and the second one is not
a mechanical word. Both kinds of mechanical words are needed: the upper mechanical word of
irrational slope `α` and intercept `0` is not a lower mechanical word of slope `α`.

## References

* P. Alessandri, V. Berthé, *Three distance theorems and combinatorics on words*, Enseign. Math.
  44 (1998), 103–132, §2.
-/

public section

open Finset

namespace TauCeti.Examples.BalancedWord

/-! ### Mechanical words -/

/-- The Fibonacci word is balanced and not eventually periodic. -/
example :
    let α := 2 - Real.goldenRatio
    let u : ℕ → ℤ := fun n ↦ ⌊((n : ℝ) + 1) * α + α⌋ - ⌊(n : ℝ) * α + α⌋
    IsBalancedWord u ∧ ¬∃ N p, 0 < p ∧ ∀ n ≥ N, u (n + p) = u n :=
  isBalancedWord_and_not_eventually_periodic_iff.2
    ⟨_, _, by simpa using Real.goldenRatio_irrational.intCast_sub 2, .inl fun _ ↦ rfl⟩

/-- Both kinds of mechanical words are needed: the upper mechanical word of irrational slope `α`
and intercept `0` is not a lower mechanical word of slope `α`, whatever the intercept. -/
example {α : ℝ} (hα : Irrational α) (ρ : ℝ) :
    ¬∀ n : ℕ, ⌈((n : ℝ) + 1) * α⌉ - ⌈(n : ℝ) * α⌉ =
      ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋ := by
  intro h
  -- comparing the sums of the first letters bounds `⌈n α⌉ - n α` by the fractional part of `ρ`
  have key (n : ℕ) : (⌈(n : ℝ) * α⌉ : ℝ) - n * α ≤ Int.fract ρ := by
    have h₁ : ⌊(n : ℝ) * α + ρ⌋ - ⌊ρ⌋ = ⌈(n : ℝ) * α⌉ := by
      have h₂ := sum_range_sub (fun k : ℕ ↦ ⌊(k : ℝ) * α + ρ⌋) n
      have h₃ := sum_range_sub (fun k : ℕ ↦ ⌈(k : ℝ) * α⌉) n
      simp only [Nat.cast_add_one, Nat.cast_zero, zero_mul, zero_add, Int.ceil_zero, sub_zero, h]
        at h₂ h₃
      exact h₂.symm.trans h₃
    rw [← h₁, Int.fract]
    push_cast
    linarith [Int.floor_le (n * α + ρ)]
  -- but `n α` comes as close to an integer from above as one likes
  obtain ⟨q, -, p, hp₀, hp₁⟩ :=
    hα.neg.exists_int_sub_nat_mul_mem_Ioo (sub_pos.2 (Int.fract_lt_one ρ))
  have hceil : ⌈(q : ℝ) * α⌉ = -p + 1 := by
    have := Int.fract_nonneg ρ
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have := key q
  rw [hceil] at this
  push_cast at this
  linarith

/-! ### The hypotheses of the characterisation of Sturmian words -/

/-- The word `0100000…` is binary and balanced, but eventually periodic. -/
example :
    let u : ℕ → ℤ := fun n ↦ if n = 1 then 1 else 0
    (∀ n, u n = 0 ∨ u n = 1) ∧ IsBalancedWord u ∧ ∃ N p, 0 < p ∧ ∀ n ≥ N, u (n + p) = u n := by
  intro u
  have h (i n : ℕ) : 0 ≤ ∑ k ∈ range n, u (i + k) ∧ ∑ k ∈ range n, u (i + k) ≤ 1 := by
    refine ⟨sum_nonneg fun k _ ↦ by simp only [u]; split_ifs <;> simp, ?_⟩
    have hcard : #{k ∈ range n | i + k = 1} ≤ 1 :=
      card_le_one.2 fun a ha b hb ↦ by simp only [mem_filter] at ha hb; lia
    simpa [u, sum_ite] using hcard
  refine ⟨fun n ↦ by simp only [u]; split_ifs <;> simp, isBalancedWord_of_forall_le
    fun i j n ↦ by linarith [(h i n).2, (h j n).1], 2, 1, one_pos, fun n hn ↦ ?_⟩
  simp only [u]
  rw [ite_eq_right (by lia), ite_eq_right (by lia)]

/-- The word `5 + s`, for `s` the lower mechanical word of slope `√2 - 1` and intercept `0`, is
balanced and not eventually periodic, but it is not binary. -/
example :
    let u : ℕ → ℤ := fun n ↦ 5 + (⌊((n : ℝ) + 1) * (√2 - 1)⌋ - ⌊(n : ℝ) * (√2 - 1)⌋)
    IsBalancedWord u ∧ (¬∃ N p, 0 < p ∧ ∀ n ≥ N, u (n + p) = u n) ∧ u 0 = 5 := by
  intro u
  -- `u` is the lower mechanical word of slope `5 + (√2 - 1)`
  have hu (n : ℕ) : u n = ⌊((n : ℝ) + 1) * ((5 : ℤ) + (√2 - 1)) + 0⌋ -
      ⌊(n : ℝ) * ((5 : ℤ) + (√2 - 1)) + 0⌋ := by
    have h₁ : ((n : ℝ) + 1) * ((5 : ℤ) + (√2 - 1)) + 0 =
        ((n + 1) * 5 : ℤ) + (n + 1) * (√2 - 1) := by push_cast; ring
    have h₂ : (n : ℝ) * ((5 : ℤ) + (√2 - 1)) + 0 = (n * 5 : ℤ) + n * (√2 - 1) := by
      push_cast; ring
    rw [h₁, h₂, Int.floor_intCast_add, Int.floor_intCast_add]
    ring
  have hirr : Irrational (√2 - 1) := by simpa using irrational_sqrt_two.sub_intCast 1
  have h := isBalancedWord_and_not_eventually_periodic_iff.2
    ⟨_, 0, hirr.intCast_add 5, .inl hu⟩
  have h₁ : 1 < √2 := Real.one_lt_sqrt_two
  have h₂ : √2 < 2 := Real.sqrt_two_lt_three_halves.trans (by norm_num)
  have hf : ⌊√2 - 1⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith, by linarith⟩
  exact ⟨h.1, h.2, by simp [u, hf]⟩

/-- The Thue–Morse word `0110100110010110…` is not balanced: it contains `11` and `00`. -/
example : ¬IsBalancedWord fun n ↦ ((thueMorse n).val : ℤ) := by
  intro h
  have h₁ := h.sum_le_sum_add_one 1 5 2
  have h₂ : thueMorse 2 = 1 := by simpa using thueMorse_two_mul 1
  have h₅ : thueMorse 5 = 0 := by
    simpa [h₂, CharTwo.add_self_eq_zero] using thueMorse_two_mul_add_one 2
  have h₆ : thueMorse 6 = 0 := by
    have h₃ : thueMorse 3 = 0 := by
      simpa [CharTwo.add_self_eq_zero] using thueMorse_two_mul_add_one 1
    simpa [h₃] using thueMorse_two_mul 3
  simp only [sum_range_succ, sum_range_zero, Nat.reduceAdd, thueMorse_one, h₂, h₅, h₆] at h₁
  revert h₁
  decide

/-- The word `0110111011110…`, with a letter `0` before each block of `k` letters `1`, for
`k = 2, 3, …`. Its letters `0` are at the positions `k (k + 5) / 2`. -/
def growingBlocks (n : ℕ) : ℤ := if ∃ k ≤ n, 2 * n = k * (k + 5) then 0 else 1

/-- The word `0110111011110…` is not balanced: its factors `0110` and `1111` have sums `2` and
`4`. -/
theorem not_isBalancedWord_growingBlocks : ¬IsBalancedWord growingBlocks := by
  intro h
  have := h.sum_le_sum_add_one 8 0 4
  revert this
  decide

/-- The word `0110111011110…` is not eventually periodic, since the blocks of letters `1` get longer
and longer. -/
theorem not_eventually_periodic_growingBlocks :
    ¬∃ N p, 0 < p ∧ ∀ n ≥ N, growingBlocks (n + p) = growingBlocks n := by
  rintro ⟨N, p, hp, h⟩
  -- the letter `0` before the block of length `N + p + 2`
  obtain ⟨t, ht⟩ : ∃ t, 2 * t = (N + p) * (N + p + 5) := by
    have : Even ((N + p) * (N + p + 5)) := by
      rcases Nat.even_or_odd (N + p) with h | h
      · exact h.mul_right _
      · exact (h.add_odd (by decide)).mul_left _
    obtain ⟨t, ht⟩ := this
    exact ⟨t, by lia⟩
  have ht' : N + p ≤ t := by nlinarith
  have h₀ : growingBlocks t = 0 := ite_eq_left ⟨N + p, ht', ht⟩
  have h₁ : growingBlocks (t + p) = 1 := by
    refine ite_eq_right ?_
    rintro ⟨j, -, hj⟩
    have hlo : N + p < j := by by_contra; nlinarith
    have hhi : j < N + p + 1 := by by_contra; nlinarith
    lia
  rw [h t (by lia), h₀] at h₁
  exact zero_ne_one h₁

/-- The word `0110111011110…` is binary and not eventually periodic, and it is not a mechanical word
of any slope and intercept. -/
example : (∀ n, growingBlocks n = 0 ∨ growingBlocks n = 1) ∧
    (¬∃ N p, 0 < p ∧ ∀ n ≥ N, growingBlocks (n + p) = growingBlocks n) ∧
    ∀ α ρ : ℝ, (growingBlocks ≠ fun n : ℕ ↦ ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋) ∧
      growingBlocks ≠ fun n : ℕ ↦ ⌈((n : ℝ) + 1) * α + ρ⌉ - ⌈(n : ℝ) * α + ρ⌉ :=
  ⟨fun n ↦ by unfold growingBlocks; split_ifs <;> simp, not_eventually_periodic_growingBlocks,
    fun _ _ ↦
      ⟨fun h ↦ not_isBalancedWord_growingBlocks
        (isBalancedWord_of_eq_floor_or_eq_ceil (.inl (congrFun h))),
      fun h ↦ not_isBalancedWord_growingBlocks
        (isBalancedWord_of_eq_floor_or_eq_ceil (.inr (congrFun h)))⟩⟩

end TauCeti.Examples.BalancedWord
