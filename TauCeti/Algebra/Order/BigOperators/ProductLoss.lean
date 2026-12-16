/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounding the loss in a finite product

Decreasing each factor by at most `a i` costs at most the sum of `a i` times the
product of the remaining original factors. For natural numbers the same estimate
controls the loss in the square of a product, even when some decreases truncate
a factor to zero.

This is the numerical step in Weibo Fu, *Sharp bounds for multiplicities of Bianchi
modular forms*, arXiv:2201.11190v2, proof of Theorem 3.2.
-/

public section

namespace Finset

variable {ι : Type*} [DecidableEq ι]

/-- A bound for the decrease of a product of nonnegative factors in terms of
upper bounds for the individual decreases. -/
theorem prod_le_prod_add_sum_mul_prod_erase {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (s : Finset ι) {x y a : ι → R}
    (hy : ∀ i ∈ s, 0 ≤ y i) (hyx : ∀ i ∈ s, y i ≤ x i)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hx : ∀ i ∈ s, x i ≤ y i + a i) :
    ∏ i ∈ s, x i ≤ (∏ i ∈ s, y i) + ∑ i ∈ s, a i * ∏ j ∈ s.erase i, x j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    have hsub := subset_insert b s
    have hm := mem_insert_self b s
    have hx₀ : ∀ i ∈ s, 0 ≤ x i := fun i hi ↦ (hy i (hsub hi)).trans (hyx i (hsub hi))
    have ih' := ih (fun i hi ↦ hy i (hsub hi)) (fun i hi ↦ hyx i (hsub hi))
      (fun i hi ↦ ha i (hsub hi)) (fun i hi ↦ hx i (hsub hi))
    rw [prod_insert hb, prod_insert hb, sum_insert hb, erase_insert hb]
    calc
      x b * ∏ i ∈ s, x i
        ≤ (y b + a b) * ∏ i ∈ s, x i := by
          gcongr
          · exact prod_nonneg hx₀
          · exact hx b hm
      _ = y b * ∏ i ∈ s, x i + a b * ∏ i ∈ s, x i := add_mul ..
      _ ≤ y b * ((∏ i ∈ s, y i) + ∑ i ∈ s, a i * ∏ j ∈ s.erase i, x j) +
          a b * ∏ i ∈ s, x i := by
          gcongr
          exact hy b hm
      _ = y b * ∏ i ∈ s, y i +
          (a b * ∏ i ∈ s, x i + ∑ i ∈ s, a i * (y b * ∏ j ∈ s.erase i, x j)) := by
          simp only [mul_add, mul_sum, mul_left_comm (y b)]
          ring
      _ ≤ y b * ∏ i ∈ s, y i +
          (a b * ∏ i ∈ s, x i + ∑ i ∈ s, a i * ∏ j ∈ (insert b s).erase i, x j) := by
          gcongr with i hi
          · exact ha i (hsub hi)
          · rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi hb).symm,
              prod_insert fun h ↦ hb (mem_of_mem_erase h)]
            gcongr
            · exact prod_nonneg fun j hj ↦ hx₀ j (mem_of_mem_erase hj)
            · exact hyx b hm

/-- For natural factors, the loss in the squared product under truncated subtraction
is at most twice the original product times the sum of the individual losses weighted
by the complementary products. -/
theorem prod_sq_le_prod_tsub_sq_add (s : Finset ι) (x a : ι → ℕ) :
    (∏ i ∈ s, x i) ^ 2 ≤ (∏ i ∈ s, (x i - a i)) ^ 2 +
      (2 * ∑ i ∈ s, a i * ∏ j ∈ s.erase i, x j) * ∏ i ∈ s, x i := by
  have h := s.prod_le_prod_add_sum_mul_prod_erase (x := x) (y := fun i ↦ x i - a i)
    (a := a) (fun _ _ ↦ Nat.zero_le _) (fun _ _ ↦ Nat.sub_le ..)
    (fun _ _ ↦ Nat.zero_le _) (fun i _ ↦ by omega)
  nlinarith [Nat.mul_le_mul_right (∏ i ∈ s, x i) h,
    two_mul_le_add_sq (∏ i ∈ s, x i) (∏ i ∈ s, (x i - a i))]

end Finset
