/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Real.Pi.Wallis
import TauCeti.Data.Nat.Choose.Unimodal

/-!
# Reusken's lemma

In a normed ring with `‖1‖ = 1`, every `B` with `‖B‖ ≤ 1` satisfies
`‖(1 - B) (1 + B) ^ n‖ ≤ 2 C(n, n / 2)` (`TauCeti.norm_one_sub_mul_one_add_pow_le`): expanding,
`(1 - B) (1 + B) ^ n = 1 - B ^ (n + 1) + ∑_{k < n} (C(n, k + 1) - C(n, k)) B ^ (k + 1)`, and the
coefficients have total variation `2 C(n, n / 2) - 2`.

Substituting `B = 1 - 2 X` gives **Reusken's lemma** in a normed real algebra: if
`‖1 - 2 X‖ ≤ 1`, then `‖X (1 - X) ^ n‖ ≤ √(2 / (π n))` for `n ≠ 0`
(`TauCeti.norm_mul_one_sub_pow_le_of_norm_one_sub_two_mul_le`). With `X = W⁻¹ A` this is the
smoothing property of the damped iteration `I - W⁻¹ A`, used for nonsymmetric smoothers in the
convergence theory of multigrid methods.

## References

* A. Reusken, *A new lemma in multigrid convergence theory*, Report RANA 91-07, Eindhoven
  University of Technology, 1991.
* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, 2nd ed., Springer,
  2016, Theorem 11.30.
-/

public section

open Finset Real

namespace TauCeti

/-- The expansion of `(1 - B) (1 + B) ^ n` in powers of `B`, with the constant term `1` and the
top term `-B ^ (n + 1)` split off and the remaining coefficients the differences
`C(n, k + 1) - C(n, k)`. -/
theorem one_sub_mul_one_add_pow_eq {R : Type*} [Ring R] (B : R) (n : ℕ) :
    (1 - B) * (1 + B) ^ n =
      1 - B ^ (n + 1) + ∑ k ∈ range n, ((n.choose (k + 1) : ℤ) - n.choose k) • B ^ (k + 1) := by
  have hpow : (1 + B) ^ n = ∑ k ∈ range (n + 1), (n.choose k : ℤ) • B ^ k := by
    rw [add_comm, (Commute.one_right B).add_pow]
    refine sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, natCast_zsmul, nsmul_eq_mul, Nat.cast_comm]
  have hB : ∀ k, B * B ^ k = B ^ (k + 1) := fun k => (pow_succ' B k).symm
  rw [hpow, sub_mul, one_mul, mul_sum, sum_range_succ', sum_range_succ]
  simp only [mul_smul_comm, hB, sub_zsmul, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
    one_zsmul, pow_zero]
  rw [sum_add_distrib, sum_neg_distrib]
  abel

section NormedRing

variable {R : Type*} [NormedRing R] [NormOneClass R]

/-- **The polynomial bound behind Reusken's lemma**: in a normed ring with `‖1‖ = 1`, every `B`
with `‖B‖ ≤ 1` satisfies `‖(1 - B) (1 + B) ^ n‖ ≤ 2 C(n, n / 2)`. -/
theorem norm_one_sub_mul_one_add_pow_le {B : R} (hB : ‖B‖ ≤ 1) (n : ℕ) :
    ‖(1 - B) * (1 + B) ^ n‖ ≤ 2 * n.choose (n / 2) := by
  have hpow : ∀ k, ‖B ^ k‖ ≤ 1 := fun k =>
    (norm_pow_le B k).trans (pow_le_one₀ (norm_nonneg B) hB)
  have hsum : ∑ k ∈ range n, |((n.choose (k + 1) : ℤ) - n.choose k : ℝ)| =
      2 * n.choose (n / 2) - 2 := by
    exact_mod_cast Nat.sum_range_abs_choose_succ_sub_choose n
  rw [one_sub_mul_one_add_pow_eq]
  calc _ ≤ ‖(1 : R) - B ^ (n + 1)‖ +
        ‖∑ k ∈ range n, ((n.choose (k + 1) : ℤ) - n.choose k) • B ^ (k + 1)‖ := norm_add_le _ _
    _ ≤ (1 + 1) + ∑ k ∈ range n, |((n.choose (k + 1) : ℤ) - n.choose k : ℝ)| := by
      gcongr
      · exact (norm_sub_le _ _).trans (by rw [norm_one]; gcongr; exact hpow _)
      · refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
        refine (norm_zsmul_le _ _).trans ?_
        rw [Int.norm_eq_abs]
        push_cast
        exact mul_le_of_le_one_right (abs_nonneg _) (hpow _)
    _ = 2 * n.choose (n / 2) := by rw [hsum]; ring

end NormedRing

/-- **Reusken's lemma**: in a normed real algebra with `‖1‖ = 1`, if `‖1 - 2 X‖ ≤ 1`, then
`‖X (1 - X) ^ n‖ ≤ √(2 / (π n))` for every `n ≠ 0`. -/
theorem norm_mul_one_sub_pow_le_of_norm_one_sub_two_mul_le {R : Type*} [NormedRing R]
    [NormedAlgebra ℝ R] [NormOneClass R] {X : R} (hX : ‖1 - 2 * X‖ ≤ 1) {n : ℕ} (hn : n ≠ 0) :
    ‖X * (1 - X) ^ n‖ ≤ √(2 / (π * n)) := by
  have h2X : (2 : R) * X = (2 : ℝ) • X := by rw [two_mul, two_smul]
  have hsub : 1 - (1 - 2 * X) = (2 : ℝ) • X := by rw [sub_sub_cancel, h2X]
  have hadd : 1 + (1 - 2 * X) = (2 : ℝ) • (1 - X) := by
    rw [two_smul]
    noncomm_ring
  have hid : (1 - (1 - 2 * X)) * (1 + (1 - 2 * X)) ^ n = (2 : ℝ) ^ (n + 1) • (X * (1 - X) ^ n) := by
    rw [hsub, hadd, smul_pow, smul_mul_smul_comm, pow_succ']
  have key := norm_one_sub_mul_one_add_pow_le hX n
  rw [hid, norm_smul, norm_pow, Real.norm_two] at key
  have hpos : 0 < √(π * n / 2) := Real.sqrt_pos.2 (by positivity)
  have hmid := Nat.choose_middle_mul_sqrt_pi_mul_div_two_le_two_pow n
  rw [show 2 / (π * n) = (π * n / 2)⁻¹ by rw [inv_div], Real.sqrt_inv, ← one_div, le_div_iff₀ hpos]
  -- `key : 2 ^ (n + 1) * ‖X * (1 - X) ^ n‖ ≤ 2 * C(n, n / 2)` and
  -- `hmid : C(n, n / 2) * √(π n / 2) ≤ 2 ^ n`.
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [pow_succ] at key
  nlinarith [mul_le_mul_of_nonneg_right key hpos.le]

end TauCeti
