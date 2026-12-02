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
import TauCeti.GroupTheory.Perm.FiberSubgroup

/-!
# Multiplicities of primes in multinomial coefficients, and fiber counts

Successively choosing the parts of a multinomial coefficient lets us apply the binomial
multiplicity bound from Kummer's theorem to each choice. The resulting size bound is useful
for clearing multinomial denominators in a local ring.

Orbit-stabilizer counting over fiber-preserving permutations
(`TauCeti.sum_natCard_fiberSubgroup_smul`) counts functions `e : ι → α` whose fiber cardinalities
equal a given tuple `k` with `∑ j, k j = Fintype.card ι`: there are
`Nat.multinomial Finset.univ k` such functions (`TauCeti.card_filter_count_eq_multinomial`).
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

end Finset

namespace TauCeti

open Finset

/-- The number of functions `e : ι → α` whose fiber cardinalities `j ↦ #{i | e i = j}` equal a
given tuple `k ∈ piAntidiag Finset.univ (Fintype.card ι)` is `Nat.multinomial Finset.univ k`. -/
theorem card_filter_count_eq_multinomial {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {k : α → ℕ}
    (hk : k ∈ piAntidiag (univ : Finset α) (Fintype.card ι)) :
    #{e : ι → α | (fun j : α => #{i : ι | e i = j}) = k} = Nat.multinomial univ k := by
  have hsum := sum_natCard_fiberSubgroup_smul (α := ι) (ι := α) (M := ℕ)
    fun d => if d = k then 1 else 0
  have hlhs : ∑ e : ι → α,
      Nat.card (fiberSubgroup e) • (if (fun j : α => #{i : ι | e i = j}) = k then 1 else 0) =
      #{e : ι → α | (fun j : α => #{i : ι | e i = j}) = k} * ∏ j : α, (k j).factorial := by
    have hterms : (∑ e : ι → α, Nat.card (fiberSubgroup e) •
        (if (fun j : α => #{i : ι | e i = j}) = k then 1 else 0)) =
        ∑ e : ι → α, (if (fun j : α => #{i : ι | e i = j}) = k then
          ∏ j : α, (k j).factorial else 0) :=
      sum_congr rfl fun e _ => by
        split_ifs with he
        · rw [natCard_fiberSubgroup]; simp [← congr_fun he]
        · simp
    rw [hterms, ← sum_filter, sum_const, smul_eq_mul]
  have hrhs : (Fintype.card ι).factorial •
      ∑ d ∈ piAntidiag univ (Fintype.card ι), (if d = k then 1 else 0) =
      Nat.multinomial univ k * ∏ j : α, (k j).factorial := by
    simp only [sum_ite_eq', hk, ↓reduceIte, smul_eq_mul, mul_one]
    rw [← (mem_piAntidiag.mp hk).1, ← Nat.multinomial_spec, mul_comm]
  exact Nat.mul_right_cancel (prod_pos fun j _ => Nat.factorial_pos _)
    (hlhs.symm.trans (hsum.trans hrhs))

end TauCeti
