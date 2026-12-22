/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.Combinatorics.Additive.Polynomial.MonomialCount.Basic
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Data.Nat.Choose.Multinomial

/-!
# Monomial counts as sums of multinomial coefficients

An exponent vector `e : Fin n → Fin q` has a type `k : Fin q → ℕ`, where `k j` is the number of
coordinates equal to `j`; the type sums to `n`, there are `n! / ∏ⱼ (k j)!` vectors of each type,
and the total degree of `e` is `∑ⱼ j * k j`. Grouping the vectors counted by `monomialCount` by
their type therefore expresses it as a sum of multinomial coefficients:

* `TauCeti.Combinatorics.Additive.Polynomial.monomialCount_eq_sum_multinomial`:
  `monomialCount q n d` is the sum of `Nat.multinomial univ k` over the `k : Fin q → ℕ` summing to
  `n` with `∑ⱼ j * k j ≤ d`.
* `TauCeti.Combinatorics.Additive.Polynomial.monomialCount_three_eq_sum_factorial_div`:
  for `q = 3`, `monomialCount 3 n d` is the sum of the trinomial coefficients `n! / (a! b! c!)`
  over `a + b + c = n` with `b + 2c ≤ d`. At `d = 2n/3` this is the count that bounds cap sets
  in `𝔽₃ⁿ`.

The number of vectors of a given type is `Finset.card_filter_forall_card_filter_eq`.

## References

* Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*,
  Cambridge University Press, 2023 (author's June 18, 2024 version), Lemma 6.5.7.
-/

public section

open Finset
open scoped Nat

namespace TauCeti.Combinatorics.Additive.Polynomial

/-- **Monomial counts as sums of multinomial coefficients.** The number of exponent vectors
`e : Fin n → Fin q` of total degree at most `d` is the sum of the multinomial coefficients
`n! / ∏ⱼ (k j)!` over the `k : Fin q → ℕ` with `∑ⱼ k j = n` and `∑ⱼ j * k j ≤ d`; here `k j`
counts the coordinates of `e` equal to `j`. -/
theorem monomialCount_eq_sum_multinomial (q n : ℕ) (d : ℝ) :
    monomialCount q n d =
      ∑ k ∈ (univ : Finset (Fin q)).piAntidiag n with ((∑ j : Fin q, (j : ℕ) * k j : ℕ) : ℝ) ≤ d,
        Nat.multinomial univ k := by
  -- Group the exponent vectors by their count vectors `j ↦ #{i | e i = j}`.
  let τ : (Fin n → Fin q) → Fin q → ℕ := fun e j ↦ #{i | e i = j}
  have hdeg (e : Fin n → Fin q) : ∑ i, (e i : ℕ) = ∑ j : Fin q, (j : ℕ) * τ e j := by
    simp only [τ, ← sum_card_filter_nsmul_eq_sum_comp (fun i _ ↦ mem_univ (e i)),
      smul_eq_mul, mul_comm]
  have hτ (e : Fin n → Fin q) : τ e ∈ (univ : Finset (Fin q)).piAntidiag n := by
    simpa [τ] using (card_eq_sum_card_fiberwise (s := univ) fun i _ ↦ mem_univ (e i)).symm
  rw [monomialCount_eq_card_filter, card_eq_sum_card_fiberwise fun e _ ↦ hτ e, sum_filter]
  refine sum_congr rfl fun k hk ↦ ?_
  have hcard := card_filter_forall_card_filter_eq n k
  simp only [(mem_piAntidiag.mp hk).1, ↓reduceIte] at hcard
  split_ifs with hd
  · rw [← hcard]
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and, τ, funext_iff]
    constructor
    · exact And.right
    · intro he
      refine ⟨?_, he⟩
      rwa [hdeg, show τ e = k from funext he]
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro e he rfl
    exact hd (by simpa [hdeg] using (mem_filter.mp he).2)

/-- **Monomial counts in three letters as sums of trinomial coefficients.** The number of
exponent vectors `e : Fin n → Fin 3` of total degree at most `d` is the sum of
`n! / (a! b! c!)` over the triples `(a, b, c) = (k 0, k 1, k 2)` with `a + b + c = n` and
`b + 2c ≤ d`. At `d = 2 * n / 3` this is the monomial count of the cap-set bound in `𝔽₃ⁿ`. -/
theorem monomialCount_three_eq_sum_factorial_div (n : ℕ) (d : ℝ) :
    monomialCount 3 n d =
      ∑ k ∈ (univ : Finset (Fin 3)).piAntidiag n with ((k 1 + 2 * k 2 : ℕ) : ℝ) ≤ d,
        n ! / ((k 0)! * (k 1)! * (k 2)!) := by
  rw [monomialCount_eq_sum_multinomial]
  refine sum_congr (filter_congr fun k _ ↦ by simp [Fin.sum_univ_three]) fun k hk ↦ ?_
  rw [Nat.multinomial, (mem_piAntidiag.mp (mem_filter.mp hk).1).1, Fin.prod_univ_three]

end TauCeti.Combinatorics.Additive.Polynomial
