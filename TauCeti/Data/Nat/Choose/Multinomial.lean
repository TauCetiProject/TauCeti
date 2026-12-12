/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Multinomial coefficients

* Successively choosing the parts of a multinomial coefficient lets us apply the binomial
  multiplicity bound from Kummer's theorem to each choice. The resulting size bound is useful
  for clearing multinomial denominators in a local ring.
* Grouping the ordered `k`-tuples `t` with entries in a finite set `s` by their occurrence counts
  `i ↦ #{j | t j = i}` turns a sum over tuples of a function of these counts into a sum over the
  antidiagonal `s.piAntidiag k`, in which the count vector `α` has multiplicity
  `Nat.multinomial s α`. For `f i e = x i ^ e` this is the multinomial theorem. In the method of
  moments it regroups the expansion of a `k`-th power of a sum of independent variables by the
  multiplicity with which each variable occurs. In particular, the number of words of length `k`
  in which each letter `c` occurs `α c` times is `Nat.multinomial univ α`
  (`Finset.card_filter_forall_card_filter_eq`). Taking `f i e = x i ^ e` on a single count vector
  sums `∏ j, x (t j)` over the tuples with that count vector.
-/

public section

namespace Finset

/-- The multiplicity of `p` in a multinomial coefficient for `s.card` parts is bounded by
`s.card - 1` times the base-`p` logarithm of the sum of the parts. -/
theorem factorization_multinomial_le_mul_log {ι : Type*} (s : Finset ι) (a : ι → ℕ) (p : ℕ) :
    (Nat.multinomial s a).factorization p ≤ (s.card - 1) * Nat.log p (∑ i ∈ s, a i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have hcard : 1 ≤ s.card := hs.card_pos
    rw [Nat.multinomial_cons hi, Nat.factorization_mul
      (Nat.choose_pos (Nat.le_add_right _ _)).ne' (Nat.multinomial_pos s a).ne', Finsupp.add_apply,
      sum_cons, card_cons, Nat.add_sub_cancel]
    calc
      _ ≤ Nat.log p (a i + ∑ j ∈ s, a j) + (s.card - 1) * Nat.log p (a i + ∑ j ∈ s, a j) :=
        add_le_add Nat.factorization_choose_le_log
          (ih.trans (Nat.mul_le_mul_left _ (Nat.log_mono_right (Nat.le_add_left _ _))))
      _ = _ := by rw [← one_add_mul, Nat.add_comm 1, Nat.sub_add_cancel hcard]

/-- A sum over the ordered `k`-tuples `t` with entries in `s` of a product of terms
`f i (#{j | t j = i})`, depending only on how often each `i ∈ s` occurs in `t`, is the sum over the
count vectors `α ∈ s.piAntidiag k` of `Nat.multinomial s α * ∏ i ∈ s, f i (α i)`: exactly
`Nat.multinomial s α` tuples have count vector `α`. For `f i e = x i ^ e` both sides are expansions
of `(∑ i ∈ s, x i) ^ k`, by `Finset.sum_pow'` and `Finset.sum_pow_eq_sum_piAntidiag`. -/
theorem sum_piFinset_prod_card_filter_eq_sum_piAntidiag {ι R : Type*} [DecidableEq ι]
    [CommSemiring R] (s : Finset ι) (f : ι → ℕ → R) (k : ℕ) :
    ∑ t ∈ Fintype.piFinset fun _ : Fin k => s, ∏ i ∈ s, f i #{j | t j = i} =
      ∑ α ∈ s.piAntidiag k, Nat.multinomial s α * ∏ i ∈ s, f i (α i) := by
  -- Apply to both expansions of `(∑ i ∈ s, X i) ^ k` the linear functional sending each monomial
  -- `∏ i ∈ s, X i ^ x i` to `∏ i ∈ s, f i (x i)`.
  let L := (MvPolynomial.basisMonomials ι R).constr R fun d => ∏ i ∈ s, f i (d i)
  have hL (x : ι → ℕ) : L (∏ i ∈ s, MvPolynomial.X i ^ x i) = ∏ i ∈ s, f i (x i) := by
    have := (MvPolynomial.basisMonomials ι R).constr_basis R (fun d => ∏ i ∈ s, f i (d i))
      (Finsupp.indicator s fun i _ => x i)
    rw [MvPolynomial.coe_basisMonomials] at this
    rw [MvPolynomial.prod_X_pow, this]
    exact prod_congr rfl fun i hi => by simp [Finsupp.indicator_of_mem hi]
  have key := congrArg L ((sum_pow' s (MvPolynomial.X (R := R)) k).symm.trans
    (sum_pow_eq_sum_piAntidiag s _ k))
  simp only [map_sum, ← nsmul_eq_mul, map_nsmul, hL] at key
  simp only [nsmul_eq_mul] at key
  rw [← key]
  refine sum_congr rfl fun t ht => ?_
  rw [← prod_fiberwise_of_maps_to' fun j _ => Fintype.mem_piFinset.1 ht j]
  simp only [prod_const, hL]

/-- The number of words `w : Fin n → ι` in which each letter `c` occurs exactly `k c` times is the
multinomial coefficient `Nat.multinomial univ k` when `∑ c, k c = n`, and `0` otherwise. -/
theorem card_filter_forall_card_filter_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (k : ι → ℕ) :
    #{w : Fin n → ι | ∀ c, #{i | w i = c} = k c} =
      if ∑ c, k c = n then Nat.multinomial univ k else 0 := by
  have h := sum_piFinset_prod_card_filter_eq_sum_piAntidiag (R := ℕ) univ
    (fun c e => if e = k c then 1 else 0) n
  simp only [Fintype.piFinset_univ, prod_boole, mem_univ, forall_const, sum_boole, Nat.cast_id,
    mul_ite, mul_one, mul_zero] at h
  rw [h]
  simp only [← funext_iff, sum_ite_eq', mem_piAntidiag, mem_univ, implies_true, and_true]

/-- Summing `∏ j, f (t j)` over the `k`-tuples `t` in which each `i` occurs exactly `α i` times
gives `Nat.multinomial univ α * ∏ i, f i ^ α i` when the counts add up to `k`, and `0` otherwise:
exactly `Nat.multinomial univ α` tuples have the count vector `α`, and each contributes
`∏ i, f i ^ α i`. -/
theorem sum_filter_card_filter_prod_eq {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (f : ι → R) (k : ℕ) (α : ι → ℕ) :
    ∑ t : Fin k → ι with ∀ i, #{j | t j = i} = α i, ∏ j, f (t j) =
      if ∑ i, α i = k then (Nat.multinomial univ α : R) * ∏ i, f i ^ α i else 0 := by
  have hprod (t : Fin k → ι) (ht : ∀ i, #{j | t j = i} = α i) :
      ∏ j, f (t j) = ∏ i, f i ^ α i := by
    rw [← prod_fiberwise_of_maps_to' fun j _ ↦ mem_univ (t j)]
    simp only [prod_const, ht]
  rw [sum_congr rfl fun t ht ↦ hprod t (mem_filter.1 ht).2, sum_const,
    card_filter_forall_card_filter_eq, nsmul_eq_mul]
  split_ifs <;> simp

end Finset
