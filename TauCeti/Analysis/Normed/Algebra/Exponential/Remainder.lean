/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Data.Nat.Factorial.Field

/-!
# The Taylor remainder of the exponential in a Banach algebra

Let `a` be an element of a complete normed algebra over `ℝ`. If `‖a ^ n * exp (t a)‖ ≤ C` for
`0 ≤ t ≤ 1`, then the exponential series of `a` satisfies

```text
‖exp a - ∑ k ∈ range n, a ^ k / k!‖ ≤ C / n!
```

(`TauCeti.norm_exp_sub_sum_range_le_of_forall_norm_pow_mul_exp_smul_le`). For `n ≥ 1` this holds
with `C = ‖a‖ ^ n * Real.exp ‖a‖` (`TauCeti.norm_exp_sub_sum_range_le`), and in particular
`‖exp a - 1 - a‖ ≤ ‖a‖ ^ 2 / 2 * Real.exp ‖a‖` (`TauCeti.norm_exp_sub_one_sub_id_le`). Often `C` is
much smaller. For a complex number `a` with `re a ≤ 0`, take `C = ‖a‖ ^ n`. If `‖1 + a‖ ≤ 1`, then
multiplication by `exp (t a)` does not increase the norm
(`TauCeti.norm_exp_smul_mul_le_of_norm_one_add_le_one`), and one can take `C = ‖a ^ n‖`.
-/

public section

open Finset NormedSpace Set
open scoped Nat

namespace TauCeti

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The derivative of the Taylor polynomial of `t ↦ exp (t a)` of degree `n` is `a` times the one of
degree `n - 1`. -/
private theorem hasDerivAt_sum_range_smul_pow (a : A) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑ k ∈ range (n + 1), (s ^ k / k !) • a ^ k)
      (a * ∑ k ∈ range n, (t ^ k / k !) • a ^ k) t := by
  simp only [sum_range_succ', pow_zero, mul_sum, mul_smul_comm, ← pow_succ']
  refine (HasDerivAt.fun_sum fun k _ ↦ ?_).add_const _
  convert ((hasDerivAt_pow (k + 1) t).div_const _).smul_const (a ^ (k + 1)) using 2
  rw [Nat.add_sub_cancel, mul_div_assoc, Nat.cast_add_one,
    Nat.natCast_add_one_mul_div_factorial_succ]

variable [CompleteSpace A]

/-- **Taylor remainder of the exponential in a Banach algebra.** If `‖a ^ n * exp (t a)‖ ≤ C` for
`0 ≤ t ≤ 1`, the error after `n` terms of the exponential series of `a` is at most `C / n!`. -/
theorem norm_exp_sub_sum_range_le_of_forall_norm_pow_mul_exp_smul_le {a : A} {C : ℝ} {n : ℕ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ‖a ^ n * exp (t • a)‖ ≤ C) :
    ‖exp a - ∑ k ∈ range n, (k ! : ℝ)⁻¹ • a ^ k‖ ≤ C / n ! := by
  -- Along `t ↦ exp (t a)`, the derivative of the remainder of order `k + 1` is `a` times the
  -- remainder of order `k`. Multiply the remainder of order `k` by `a ^ m` with `m + k = n`.
  have key (k : ℕ) : ∀ m, m + k = n → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖a ^ m * (exp (t • a) - ∑ j ∈ range k, (t ^ j / j !) • a ^ j)‖ ≤ C * (t ^ k / k !) := by
    induction k with
    | zero => rintro m rfl; simpa using h
    | succ k ih =>
      intro m hm
      have hd (t : ℝ) := ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) a t).sub
        (hasDerivAt_sum_range_smul_pow a k t)).const_mul (a ^ m)
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (B' := fun t ↦ C * (t ^ k / k !))
        (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ (hd t).hasDerivWithinAt)
        (by simp [sum_range_succ']) (fun t ↦ ?_) fun t ht ↦ ?_
      · convert ((hasDerivAt_pow (k + 1) t).div_const ((k + 1)! : ℝ)).const_mul C using 2
        rw [Nat.add_sub_cancel, mul_div_assoc, Nat.cast_add_one,
          Nat.natCast_add_one_mul_div_factorial_succ]
      · rw [← mul_sub, ← mul_assoc, ← pow_succ]
        exact ih (m + 1) (by omega) t (Ico_subset_Icc_self ht)
  simpa [div_eq_mul_inv] using key n 0 (zero_add n) 1 (right_mem_Icc.2 zero_le_one)

/-- In a complete normed `ℚ`-algebra, the error after `n ≥ 1` terms of the exponential series of
`a` is at most `‖a‖ ^ n / n! * Real.exp ‖a‖`. No bound on `‖1‖` is needed, since the constant term
cancels. -/
theorem norm_exp_sub_sum_range_le {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]
    (a : A) {n : ℕ} (hn : n ≠ 0) :
    ‖exp a - ∑ k ∈ range n, (k ! : ℚ)⁻¹ • a ^ k‖ ≤ ‖a‖ ^ n / n ! * Real.exp ‖a‖ := by
  let +nondep : NormedAlgebra ℝ A := normedAlgebraReal A
  simp only [← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_inv, Rat.cast_natCast]
  rw [div_mul_eq_mul_div, mul_comm]
  refine norm_exp_sub_sum_range_le_of_forall_norm_pow_mul_exp_smul_le fun t ht ↦ ?_
  rw [((Commute.refl a).smul_right t).exp_right.pow_left n |>.eq]
  refine (norm_exp_mul_le _ _).trans (mul_le_mul ?_ (norm_pow_le' a (Nat.pos_of_ne_zero hn))
    (norm_nonneg _) (Real.exp_pos _).le)
  rw [Real.exp_le_exp, norm_smul, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg a) ht.2

/-- In a complete normed `ℚ`-algebra, the exponential agrees with its linear truncation `1 + x` up
to `‖exp x - 1 - x‖ ≤ ‖x‖ ^ 2 / 2 * Real.exp ‖x‖`. No bound on `‖1‖` is needed, since the constant
term cancels. -/
theorem norm_exp_sub_one_sub_id_le {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]
    (x : A) : ‖exp x - 1 - x‖ ≤ ‖x‖ ^ 2 / 2 * Real.exp ‖x‖ := by
  simpa [sum_range_succ, sub_sub] using norm_exp_sub_sum_range_le x two_ne_zero

end TauCeti
