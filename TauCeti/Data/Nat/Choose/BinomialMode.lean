/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Choose.BinomialWeight
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The mode of the binomial law

The binomial probabilities `b_j = p ^ j (1 - p) ^ (n - j) C(n, j)` of `j` successes in `n` trials
of rate `p` sum to `1` (`Nat.sum_binomial_eq_one`). The ratio
`b_{j+1} / b_j = (n - j) p / ((j + 1) (1 - p))` is at least `1` exactly when `j + 1 ≤ (n + 1) p`.
So `b_s` is the largest probability whenever `s ≤ (n + 1) p ≤ s + 1`, that is at a **mode** `s`,
and then `1 ≤ (n + 1) b_s`: the largest of `n + 1` numbers summing to `1` is at least their
average.

When `n p` is a natural number `s`, or when `p = s / n`, the number `s` is a mode. In these
forms the bound compares sampling a fixed number of elements with independent sampling:
conditioning independent sampling at rate `p` on having `s` elements costs at most a factor
`n + 1`.

## Main results

* `TauCeti.binomial_le_binomial_of_mem_Icc`: if `(n + 1) p` lies between `s` and `s + 1`, the
  binomial probability is largest at `s`.
* `TauCeti.one_le_add_one_mul_binomial_of_mem_Icc`: at a mode `s`, the binomial probability is at
  least `1 / (n + 1)`.
-/

public section

open Finset

namespace TauCeti

/-- **The mode of the binomial law.** If `(n + 1) p` lies between `s` and `s + 1`, for `s ≤ n`,
the binomial probability `p ^ j (1 - p) ^ (n - j) C(n, j)` is largest at `j = s`. -/
theorem binomial_le_binomial_of_mem_Icc {n s : ℕ} {p : ℝ} (hsn : s ≤ n)
    (hmode : ((n : ℝ) + 1) * p ∈ Set.Icc (s : ℝ) (s + 1)) (j : ℕ) :
    p ^ j * (1 - p) ^ (n - j) * n.choose j ≤ p ^ s * (1 - p) ^ (n - s) * n.choose s := by
  obtain ⟨h1, h2⟩ := hmode
  have hsn' : (s : ℝ) ≤ n := by exact_mod_cast hsn
  have hp : 0 ≤ p := by nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have hp1 : p ≤ 1 := by nlinarith
  set T : ℕ → ℝ := fun j => p ^ j * (1 - p) ^ (n - j) * n.choose j with hT
  -- from the mode upward the weights decrease, since `(n + 1) p ≤ s + 1 ≤ a + 1`
  have hanti : AntitoneOn T (Set.Ici s) :=
    antitoneOn_of_succ_le Set.ordConnected_Ici fun a _ ha _ => by
      rw [Order.succ_eq_add_one]
      have ha' : (s : ℝ) ≤ a := by exact_mod_cast Set.mem_Ici.1 ha
      exact binomial_succ_le hp (by nlinarith)
  rcases le_total s j with hsj | hjs
  · exact hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hsj) hsj
  rcases hp1.lt_or_eq with hp1 | rfl
  · -- up to the mode the weights increase, since `a + 1 ≤ s ≤ (n + 1) p`
    have hmono : MonotoneOn T (Set.Iic s) :=
      monotoneOn_of_le_succ Set.ordConnected_Iic fun a _ _ ha => by
        rw [Order.succ_eq_add_one] at ha ⊢
        have ha' : (a : ℝ) + 1 ≤ s := by exact_mod_cast Set.mem_Iic.1 ha
        exact binomial_le_succ (by linarith) (by nlinarith)
    exact hmono (Set.mem_Iic.2 hjs) (Set.mem_Iic.2 le_rfl) hjs
  · -- at `p = 1` the mode is `n`, the only outcome of positive probability
    obtain rfl : s = n := by
      have : (n : ℝ) ≤ s := by linarith
      exact le_antisymm hsn (by exact_mod_cast this)
    rcases hjs.lt_or_eq with hjs | rfl
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hjs)]
    · exact le_rfl

/-- **The binomial probability at a mode.** If `(n + 1) p` lies between `s` and `s + 1`, for
`s ≤ n`, the probability `p ^ s (1 - p) ^ (n - s) C(n, s)` of `s` successes is at least
`1 / (n + 1)`: it is the largest of the `n + 1` binomial probabilities, which sum to `1`. -/
theorem one_le_add_one_mul_binomial_of_mem_Icc {n s : ℕ} {p : ℝ} (hsn : s ≤ n)
    (hmode : ((n : ℝ) + 1) * p ∈ Set.Icc (s : ℝ) (s + 1)) :
    1 ≤ ((n : ℝ) + 1) * (p ^ s * (1 - p) ^ (n - s) * n.choose s) := by
  have h := sum_le_card_nsmul (range (n + 1)) _ _ fun j _ ↦
    binomial_le_binomial_of_mem_Icc hsn hmode j
  simpa [Nat.sum_binomial_eq_one] using h

end TauCeti
