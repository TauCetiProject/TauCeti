/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Nat.Factorial.Basic
import TauCeti.Algebra.Lie.AdjointAction.Basic

/-!
# Iterated commutators and divided powers

Let `x` and `y` be elements of an associative algebra, and let `aₙ` be elements with `n! aₙ = xⁿ`.
Then `(ad x)ⁿ y = n! ∑_{r ≤ n} (-1)^(n-r) aᵣ y a_{n-r}`. So a relation of Serre type between divided
powers implies the relation for iterated commutators, in every characteristic.

## Main results

* `TauCeti.LieAlgebra.ad_pow_apply_eq_zero_of_sum_eq_zero`.
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

open Finset

namespace TauCeti.LieAlgebra

/-- If `n! aₙ = xⁿ` for every `n` and `∑_{r ≤ n} (-1)ʳ aᵣ y a_{n-r} = 0`, then `(ad x)ⁿ y = 0`. -/
theorem ad_pow_apply_eq_zero_of_sum_eq_zero {S B : Type*} [CommRing S] [Ring B] [Algebra S B]
    {x y : B} {a : ℕ → B}
    (ha : ∀ n, n.factorial • a n = x ^ n) (n : ℕ)
    (h : ∑ r ∈ range (n + 1), (-1 : ℤ) ^ r • (a r * y * a (n - r)) = 0) :
    (LieAlgebra.ad S B x ^ n) y = 0 := by
  rw [ad_pow_apply, ← smul_zero ((-1 : ℤ) ^ n * n.factorial), ← h, smul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
  have hsign : (-1 : ℤ) ^ (n - r) = (-1) ^ n * (-1) ^ r := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hrn
    rw [Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← mul_pow]
    simp
  have hneg : (-x) ^ (n - r) = (-1 : ℤ) ^ (n - r) • x ^ (n - r) := by
    rw [neg_pow, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hfac : (n.factorial : ℤ) = n.choose r * r.factorial * (n - r).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hrn).symm
  rw [hneg, ← ha r, ← ha (n - r), hsign, hfac]
  simp only [← natCast_zsmul, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

end TauCeti.LieAlgebra
