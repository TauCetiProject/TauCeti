/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# Bounds for products of complements and weighted prefix sums
-/

public section

namespace Finset

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- For factors in the unit interval, the loss from multiplying their complements is at
most the sum of the individual losses. -/
theorem one_sub_prod_one_sub_le_sum {ι : Type*} (s : Finset ι) (x : ι → R)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∏ i ∈ s, (1 - x i) ≤ ∑ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs j (hj : j ∈ s) := hx j (mem_insert_of_mem hj)
    have hprod : ∏ j ∈ s, (1 - x j) ≤ 1 :=
      prod_le_one₀ (fun j hj ↦ sub_nonneg.mpr (hs j hj).2)
        (fun j hj ↦ sub_le_self _ (hs j hj).1)
    have hmul := mul_le_mul_of_nonneg_left hprod (hx i (mem_insert_self i s)).1
    rw [prod_insert hi, sum_insert hi]
    calc
      _ = x i * (∏ j ∈ s, (1 - x j)) + (1 - ∏ j ∈ s, (1 - x j)) := by ring
      _ ≤ _ := add_le_add (by simpa using hmul) (ih hs)

/-- A sequence with nonnegative prefix sums starting at one still has nonnegative prefix
sums after multiplication by nonnegative weights antitone on the positive integers. -/
theorem sum_Ioc_mul_nonneg_of_antitoneOn (f a : ℕ → R)
    (hf : ∀ i ∈ Set.Ici 1, 0 ≤ f i) (hd : AntitoneOn f (Set.Ici 1))
    (ha : ∀ n : ℕ, 0 ≤ ∑ i ∈ Ioc 0 n, a i) (N : ℕ) :
    0 ≤ ∑ i ∈ Ioc 0 N, f i * a i := by
  suffices ∀ n : ℕ, f (n + 1) * (∑ i ∈ Ioc 0 n, a i) ≤ ∑ i ∈ Ioc 0 n, f i * a i from
    (mul_nonneg (hf _ (Nat.succ_pos N)) (ha N)).trans (this N)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := hd (Nat.succ_pos n : 1 ≤ n + 1)
      (Nat.succ_pos (n + 1) : 1 ≤ n + 1 + 1) (Nat.le_succ (n + 1))
    refine (mul_le_mul_of_nonneg_right hstep (ha (n + 1))).trans ?_
    rw [sum_Ioc_succ_top (Nat.zero_le n), sum_Ioc_succ_top (Nat.zero_le n), mul_add]
    exact add_le_add_left ih _

end Finset
