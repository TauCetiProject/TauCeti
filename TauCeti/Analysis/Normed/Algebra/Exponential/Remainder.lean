/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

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

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- **Taylor remainder of the exponential in a Banach algebra.** If `‖a ^ n * exp (t a)‖ ≤ C` for
`0 ≤ t ≤ 1`, the error after `n` terms of the exponential series of `a` is at most `C / n!`. -/
theorem norm_exp_sub_sum_range_le_of_forall_norm_pow_mul_exp_smul_le {a : A} {C : ℝ} {n : ℕ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ‖a ^ n * exp (t • a)‖ ≤ C) :
    ‖exp a - ∑ k ∈ range n, (k ! : ℝ)⁻¹ • a ^ k‖ ≤ C / n ! := by
  -- This is Taylor's theorem for `t ↦ exp (t a)` on `[0, 1]`, whose derivative of order `k` is
  -- `a ^ k * exp (t a)`.
  let F (k : ℕ) (t : ℝ) : A := a ^ k * exp (t • a)
  have hF (k : ℕ) (t : ℝ) : HasDerivAt (F k) (F (k + 1) t) t := by
    simpa only [F, pow_succ, mul_assoc] using
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) a t).const_mul (a ^ k)
  have hcont (k : ℕ) : ContDiff ℝ k (F 0) :=
    (contDiff_of_derivative_tower F hF).of_le (mod_cast le_top)
  have hiter (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin k (F 0) (Icc 0 1) t = F k t := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hcont k).contDiffAt ht, iteratedDeriv_eq_of_derivative_tower hF]
  have key := norm_sub_sum_range_iteratedDerivWithin_Icc_le (hcont n).contDiffOn
    (right_mem_Icc.2 zero_le_one) fun t ht ↦ (congrArg norm (hiter n ht)).trans_le (h t ht)
  simp only [hiter _ (left_mem_Icc.2 zero_le_one)] at key
  simpa [F] using key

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
