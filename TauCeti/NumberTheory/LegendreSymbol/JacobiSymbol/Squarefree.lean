/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import TauCeti.Data.Nat.Squarefree.Sum

/-!
# Removing square factors from Jacobi denominators

The proof of Corollary 4 in D. R. Heath-Brown, *A mean value estimate for real character
sums* (1995), §9, groups odd denominators by their square part. Within each group the
coprimality restriction on the numerator is independent of the remaining squarefree modulus.
-/

public section

open Finset

namespace TauCeti

/-- A square factor in the denominator leaves the Jacobi symbol unchanged when its root
is coprime to the numerator, and makes the symbol vanish otherwise. -/
theorem jacobiSym_sq_mul_right (a : ℤ) {r k : ℕ} (hr : r ≠ 0) (hk : k ≠ 0) :
    jacobiSym a (r ^ 2 * k) = if a.gcd r = 1 then jacobiSym a k else 0 := by
  rw [jacobiSym.mul_right' _ (pow_ne_zero _ hr) hk, jacobiSym.pow_right]
  split
  next h => rw [jacobiSym.sq_one h, one_mul]
  next h =>
    have : NeZero r := ⟨hr⟩
    rw [jacobiSym.eq_zero_iff_not_coprime.mpr h, zero_pow (by decide : 2 ≠ 0), zero_mul]

/-- Removing a square factor from the denominator restricts the numerator to indices
coprime to its root. Neither factor needs to be odd or squarefree. -/
theorem sum_jacobiSym_sq_mul_smul {R : Type*} [AddCommMonoid R] [SMulWithZero ℤ R]
    {r k : ℕ} (hr : r ≠ 0) (hk : k ≠ 0) (T : Finset ℕ) (a : ℕ → R) :
    ∑ n ∈ T, jacobiSym n (r ^ 2 * k) • a n =
      ∑ n ∈ T with n.Coprime r, jacobiSym n k • a n := by
  rw [sum_filter]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [jacobiSym_sq_mul_right _ hr hk, Int.gcd_natCast_natCast, ite_smul, zero_smul]

/-- Reduce odd Jacobi denominators to squarefree ones. Taking `F m z = b m * z` gives
the bilinear decomposition, while `F m z = ‖z‖ ^ 2` gives the second moment.
For complex coefficients `zsmul_eq_mul` converts the integer action to multiplication. -/
theorem sum_Icc_filter_odd_jacobiSym_eq_sum_squarefree {A R : Type*} [AddCommMonoid A]
    [AddCommMonoid R] [SMulWithZero ℤ R] (M : ℕ) (T : Finset ℕ) (a : ℕ → R) (F : ℕ → R → A) :
    ∑ m ∈ Icc 1 M with Odd m, F m (∑ n ∈ T, jacobiSym n m • a n) =
      ∑ r ∈ Icc 1 M.sqrt with Odd r,
        ∑ k ∈ Icc 1 (M / r ^ 2) with Odd k ∧ Squarefree k,
          F (r ^ 2 * k) (∑ n ∈ T with n.Coprime r, jacobiSym n k • a n) := by
  rw [sum_Icc_filter_odd_eq_sum_squarefree]
  refine sum_congr rfl fun r hr ↦ sum_congr rfl fun k hk ↦ congrArg (F _) ?_
  exact sum_jacobiSym_sq_mul_smul (Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hr).1).1)
    (mem_filter.mp hk).2.2.ne_zero T a

end TauCeti
