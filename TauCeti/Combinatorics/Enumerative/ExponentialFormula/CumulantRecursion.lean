/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExponentialFormula.Cumulant
import TauCeti.Combinatorics.Enumerative.ExponentialFormula.BellPolynomial

/-!
# The recursion for cumulants

The cumulant sequence `κ = cumulantSeq μ` of a sequence `μ`, thought of as a sequence of moments,
satisfies `κ_{n+1} = μ_{n+1} - ∑_{k<n} (n choose k) κ_{k+1} μ_{n-k}`. With `κ₀ = 0` this determines
`κ`, and it expresses the first cumulants through the moments. Neither side of these formulas
involves the entry `μ₀`, so nothing is assumed about it. For the moments `μₙ = ∫ xⁿ dP` of a
probability law of mean `0` and variance `1`, the formulas give `κ₃ = μ₃` and `κ₄ = μ₄ - 3`.

## Main results

* `TauCeti.cumulantSeq_succ`: the recursion.
* `TauCeti.cumulantSeq_one`, `TauCeti.cumulantSeq_two`, `TauCeti.cumulantSeq_three`,
  `TauCeti.cumulantSeq_four`: the first four cumulants.

## References

* P. Hall, *The Bootstrap and Edgeworth Expansion*, Springer, 1992, §2.2, (2.6), p. 42.
-/

public section

open Finset

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- **The recursion for cumulants**: `κ_{n+1} = μ_{n+1} - ∑_{k<n} (n choose k) κ_{k+1} μ_{n-k}`
for the cumulant sequence `κ` of any sequence `μ` in a commutative ring. -/
theorem cumulantSeq_succ (μ : ℕ → R) (n : ℕ) :
    cumulantSeq μ (n + 1) =
      μ (n + 1) - ∑ k ∈ range n, (n.choose k : R) * cumulantSeq μ (k + 1) * μ (n - k) := by
  -- The entry `μ 0` occurs on neither side, so it may be replaced by `1`.
  set ν := Function.update μ 0 1
  have hν {m : ℕ} (hm : m ≠ 0) : ν m = μ m := Function.update_of_ne hm _ _
  have hκ (m : ℕ) : cumulantSeq μ (m + 1) = cumulantSeq ν (m + 1) := by
    rw [cumulantSeq_of_ne_zero _ m.succ_ne_zero, cumulantSeq_of_ne_zero _ m.succ_ne_zero]
    exact sum_congr rfl fun P _ ↦ congrArg _ <| prod_congr rfl fun B hB ↦
      (hν (P.nonempty_of_mem_parts hB).card_ne_zero).symm
  -- The recurrence of the complete Bell polynomials, at the cumulants of `ν`.
  have h := congrArg (MvPolynomial.eval (cumulantSeq ν)) (MvPolynomial.completeBell_succ R n)
  simp only [map_sum, map_mul, map_natCast, MvPolynomial.eval_X, MvPolynomial.eval_completeBell,
    blockProductSum_cumulantSeq ν (Function.update_self ..)] at h
  rw [sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
    show ν 0 = 1 from Function.update_self .., mul_one, hν n.succ_ne_zero] at h
  rw [h, hκ]
  refine (sub_eq_of_eq_add' (congrArg (· + _) (sum_congr rfl fun k hk ↦ ?_))).symm
  rw [hκ, hν (Nat.sub_ne_zero_of_lt (mem_range.1 hk))]

/-- The first cumulant is the first moment. -/
@[simp]
theorem cumulantSeq_one (μ : ℕ → R) : cumulantSeq μ 1 = μ 1 := by
  simpa using cumulantSeq_succ μ 0

/-- The second cumulant `μ₂ - μ₁²`: for the moments of a probability law, the variance. -/
theorem cumulantSeq_two (μ : ℕ → R) : cumulantSeq μ 2 = μ 2 - μ 1 ^ 2 := by
  rw [cumulantSeq_succ]
  simp [sq]

/-- The third cumulant `μ₃ - 3 μ₁ μ₂ + 2 μ₁³`. -/
theorem cumulantSeq_three (μ : ℕ → R) :
    cumulantSeq μ 3 = μ 3 - 3 * μ 1 * μ 2 + 2 * μ 1 ^ 3 := by
  rw [cumulantSeq_succ]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub,
    cumulantSeq_one, cumulantSeq_two, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one,
    Nat.cast_ofNat]
  ring

/-- The fourth cumulant `μ₄ - 4 μ₁ μ₃ - 3 μ₂² + 12 μ₁² μ₂ - 6 μ₁⁴`. -/
theorem cumulantSeq_four (μ : ℕ → R) :
    cumulantSeq μ 4 =
      μ 4 - 4 * μ 1 * μ 3 - 3 * μ 2 ^ 2 + 12 * μ 1 ^ 2 * μ 2 - 6 * μ 1 ^ 4 := by
  have h32 : Nat.choose 3 2 = 3 := by decide
  rw [cumulantSeq_succ]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub,
    cumulantSeq_one, cumulantSeq_two, cumulantSeq_three, Nat.choose_zero_right,
    Nat.choose_one_right, h32, Nat.cast_one, Nat.cast_ofNat]
  ring

end TauCeti
