/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Set.Defs
public import TauCeti.Data.Nat.Choose.Binomial.Weight
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.Linarith

/-!
# The mode of the binomial law

The binomial probabilities `b_j = p ^ j (1 - p) ^ (n - j) C(n, j)` of `j` successes in `n` trials
of rate `p` sum to `1` (`add_pow`). Consecutive probabilities satisfy
`b_{j+1} (j + 1) (1 - p) = b_j (n - j) p` (`TauCeti.binomial_succ_right_mul`), so for `j < n` and a
rate in `(0, 1)` the probability does not decrease from `j` to `j + 1` exactly when
`j + 1 ≤ (n + 1) p`. At the rate `0` the law is the point mass at `0`, and at the rate `1` the
point mass at `n`. Hence for `s ≤ n` with `s ≤ (n + 1) p ≤ s + 1`, that is at a **mode** `s`,
the probability `b_s` is the largest, and then `1 ≤ (n + 1) b_s`: the largest of `n + 1` numbers
summing to `1` is at least their average.

When `n p` is a natural number `s ≤ n`, for instance when `0 < n` and `p = s / n` with `s ≤ n`,
the number `s` is a mode; with no trials, `n = 0`, the mode is `s = 0` at every rate. In these
forms the bound compares sampling a fixed number of elements with independent sampling:
conditioning independent sampling at rate `p` on having `s` elements costs at most a factor
`n + 1`.

## Main results

* `TauCeti.binomial_le_binomial_of_mem_Icc`: if `s ≤ n` and `(n + 1) p` lies between `s` and
  `s + 1`, the binomial probability is largest at `s`.
* `TauCeti.add_one_mul_mem_Icc_of_mul_eq`: an integral mean `n p = s` is a mode.
* `TauCeti.one_le_add_one_mul_binomial_of_mem_Icc`: if `s ≤ n` and `(n + 1) p` lies between `s`
  and `s + 1`, the binomial probability at `s` is at least `1 / (n + 1)`.
-/

public section

open Finset

namespace TauCeti

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **The mode of the binomial law.** If `(n + 1) p` lies between `s` and `s + 1`, for `s ≤ n`,
the binomial probability `p ^ j (1 - p) ^ (n - j) C(n, j)` is largest at `j = s`. -/
theorem binomial_le_binomial_of_mem_Icc {n s : ℕ} {p : R} (hsn : s ≤ n)
    (hmode : ((n : R) + 1) * p ∈ Set.Icc (s : R) (s + 1)) (j : ℕ) :
    p ^ j * (1 - p) ^ (n - j) * n.choose j ≤ p ^ s * (1 - p) ^ (n - s) * n.choose s := by
  obtain ⟨h1, h2⟩ := Set.mem_Icc.mp hmode
  have hsn' : (s : R) ≤ n := by exact_mod_cast hsn
  have hp : 0 ≤ p := by nlinarith [(Nat.cast_nonneg s : (0 : R) ≤ s)]
  have hp1 : p ≤ 1 := by nlinarith
  set T : ℕ → R := fun j => p ^ j * (1 - p) ^ (n - j) * n.choose j
  -- from the mode upward the weights decrease, since `(n + 1) p ≤ s + 1 ≤ a + 1`
  have hanti : AntitoneOn T (Set.Ici s) :=
    antitoneOn_of_succ_le Set.ordConnected_Ici fun a _ ha _ => by
      rw [Order.succ_eq_add_one]
      have ha' : (s : R) ≤ a := by exact_mod_cast Set.mem_Ici.1 ha
      exact binomial_succ_right_le_binomial hp (by nlinarith)
  rcases le_total s j with hsj | hjs
  · exact hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hsj) hsj
  rcases hp1.lt_or_eq with hp1 | rfl
  · -- up to the mode the weights increase, since `a + 1 ≤ s ≤ (n + 1) p`
    have hmono : MonotoneOn T (Set.Iic s) :=
      monotoneOn_of_le_succ Set.ordConnected_Iic fun a _ _ ha => by
        rw [Order.succ_eq_add_one] at ha ⊢
        have ha' : (a : R) + 1 ≤ s := by exact_mod_cast Set.mem_Iic.1 ha
        exact binomial_le_binomial_succ_right (by linarith) (by nlinarith)
    exact hmono (Set.mem_Iic.2 hjs) (Set.mem_Iic.2 le_rfl) hjs
  · -- at `p = 1` the mode is `n`, the only outcome of positive probability
    obtain rfl : s = n := by
      have : (n : R) ≤ s := by linarith
      exact le_antisymm hsn (by exact_mod_cast this)
    rcases hjs.lt_or_eq with hjs | rfl
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hjs)]
    · exact le_rfl

/-- **An integral mean is a mode.** If `n p = s` for a rate `p` in `[0, 1]`, then `(n + 1) p`
lies between `s` and `s + 1`. -/
theorem add_one_mul_mem_Icc_of_mul_eq {S : Type*} [Semiring S] [PartialOrder S]
    [IsOrderedAddMonoid S] {n s : ℕ} {p : S} (h : (n : S) * p = s) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ((n : S) + 1) * p ∈ Set.Icc (s : S) (s + 1) := by
  rw [add_mul, one_mul, h]
  exact Set.mem_Icc.2 ⟨le_add_of_nonneg_right hp, add_le_add_right hp1 _⟩

/-- **The binomial probability at a mode.** If `(n + 1) p` lies between `s` and `s + 1`, for
`s ≤ n`, the probability `p ^ s (1 - p) ^ (n - s) C(n, s)` of `s` successes is at least
`1 / (n + 1)`: it is the largest of the `n + 1` binomial probabilities, which sum to `1`. -/
theorem one_le_add_one_mul_binomial_of_mem_Icc {n s : ℕ} {p : R} (hsn : s ≤ n)
    (hmode : ((n : R) + 1) * p ∈ Set.Icc (s : R) (s + 1)) :
    1 ≤ ((n : R) + 1) * (p ^ s * (1 - p) ^ (n - s) * n.choose s) := by
  -- the largest of the `n + 1` probabilities is at least their average, and they sum to `1`
  have h := sum_le_card_nsmul (range (n + 1)) _ _ fun j _ ↦
    binomial_le_binomial_of_mem_Icc hsn hmode j
  rw [← add_pow, add_sub_cancel, one_pow] at h
  simpa [Nat.cast_add_one] using h

end TauCeti
