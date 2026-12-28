/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# The derivative of a power in a normed algebra

In a normed algebra `𝔸` over a nontrivially normed field `𝕜`, the derivative of `w ↦ wⁿ` at `x`
is `v ↦ ∑_{j < n} xʲ v xⁿ⁻¹⁻ʲ` (`TauCeti.fderiv_pow_ring_apply`), so its operator norm is at most
`n ‖x‖ⁿ⁻¹` (`TauCeti.norm_fderiv_pow_le`). The algebra need not be commutative or complete, and
the bound does not need `‖1‖ = 1`. With `𝕜 = ℝ` and `𝔸 = ℂ` this bounds the real derivative of a
complex power.

For two points `a, x`, the operator `TauCeti.powSlope 𝕜 a x n` sends `x - a` to `xⁿ - aⁿ`
(`TauCeti.powSlope_sub`). It varies continuously with both points
(`TauCeti.continuous_powSlope`). At `x = a`, its action agrees with the derivative above.
-/

public section

open Finset

namespace TauCeti

section PowSlope

variable (𝕜 : Type*) {𝔸 : Type*} [NontriviallyNormedField 𝕜] [SeminormedRing 𝔸]
  [NormedAlgebra 𝕜 𝔸]

/-- The two-point slope of the power map in a seminormed algebra. The powers of `x`
act on the left and the powers of `a` on the right. -/
noncomputable def powSlope (a x : 𝔸) (n : ℕ) : 𝔸 →L[𝕜] 𝔸 :=
  ∑ j ∈ range n, ContinuousLinearMap.mulLeftRight 𝕜 𝔸 (x ^ j) (a ^ (n - 1 - j))

/-- The power slope as a sum of left and right multiplication operators. -/
theorem powSlope_def (a x : 𝔸) (n : ℕ) :
    powSlope 𝕜 a x n =
      ∑ j ∈ range n, ContinuousLinearMap.mulLeftRight 𝕜 𝔸 (x ^ j) (a ^ (n - 1 - j)) :=
  (rfl)

/-- Evaluating the power slope inserts the direction between the two powers. -/
theorem powSlope_apply (a x v : 𝔸) (n : ℕ) :
    powSlope 𝕜 a x n v = ∑ j ∈ range n, x ^ j * v * a ^ (n - 1 - j) := by
  simp [powSlope_def]

/-- The power slope is jointly continuous in both points in the operator norm. -/
theorem continuous_powSlope (n : ℕ) :
    Continuous fun p : 𝔸 × 𝔸 ↦ powSlope 𝕜 p.1 p.2 n := by
  unfold powSlope
  refine continuous_finsetSum _ fun j _ ↦ ?_
  exact ((ContinuousLinearMap.mulLeftRight 𝕜 𝔸).continuous.comp
    (continuous_snd.pow j)).clm_apply (continuous_fst.pow (n - 1 - j))

/-- Applying the slope to the increment gives the exact difference of powers. -/
@[simp]
theorem powSlope_sub (a x : 𝔸) (n : ℕ) :
    powSlope 𝕜 a x n (x - a) = x ^ n - a ^ n := by
  rw [powSlope_apply, sum_range_pow_mul_sub_mul_pow]

end PowSlope

variable {𝕜 𝔸 : Type*} [NontriviallyNormedField 𝕜] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]

/-- The derivative of `w ↦ wⁿ` at `x` in a normed algebra is `v ↦ ∑_{j < n} xʲ v xⁿ⁻¹⁻ʲ`. -/
theorem fderiv_pow_ring_apply (n : ℕ) (x v : 𝔸) :
    fderiv 𝕜 (fun w : 𝔸 ↦ w ^ n) x v = ∑ j ∈ range n, x ^ j * v * x ^ (n - 1 - j) := by
  rw [fderiv_pow_ring', ← sum_range_reflect]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, Nat.pred_eq_sub_one, mul_assoc]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [mem_range] at hj
  rw [Nat.sub_sub_self (by omega : j ≤ n - 1)]

/-- The derivative of `w ↦ wⁿ` at `z` in a normed algebra has norm at most `n ‖z‖ⁿ⁻¹`, also
when `‖1‖ ≠ 1`. -/
theorem norm_fderiv_pow_le (n : ℕ) (z : 𝔸) :
    ‖fderiv 𝕜 (fun w : 𝔸 ↦ w ^ n) z‖ ≤ n * ‖z‖ ^ (n - 1) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [fderiv_pow_ring_apply]
  have hterm : ∀ j ∈ range n, ‖z ^ j * v * z ^ (n - 1 - j)‖ ≤ ‖z‖ ^ (n - 1) * ‖v‖ := by
    intro j hj
    rw [mem_range] at hj
    -- The bound `‖v * zʲ‖ ≤ ‖v‖ * ‖z‖ʲ` in the opposite ring bounds the left factor.
    have hleft : ‖z ^ j * v‖ ≤ ‖v‖ * ‖z‖ ^ j := by
      simpa only [← MulOpposite.op_pow, ← MulOpposite.op_mul, MulOpposite.norm_op] using
        norm_mul_pow_le (MulOpposite.op v) (MulOpposite.op z) j
    calc ‖z ^ j * v * z ^ (n - 1 - j)‖ ≤ ‖z ^ j * v‖ * ‖z‖ ^ (n - 1 - j) := norm_mul_pow_le _ _ _
      _ ≤ ‖v‖ * ‖z‖ ^ j * ‖z‖ ^ (n - 1 - j) := by gcongr
      _ = ‖z‖ ^ (n - 1) * ‖v‖ := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega : j ≤ n - 1), mul_comm]
  calc ‖∑ j ∈ range n, z ^ j * v * z ^ (n - 1 - j)‖ ≤ ∑ _j ∈ range n, ‖z‖ ^ (n - 1) * ‖v‖ :=
        norm_sum_le_of_le _ hterm
    _ = n * ‖z‖ ^ (n - 1) * ‖v‖ := by rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]

/-- The derivative of the term `c yⁿ` has norm at most `n ‖c‖ ‖x‖ⁿ⁻¹`. -/
theorem norm_smul_fderiv_pow_le (c : 𝕜) (n : ℕ) (x : 𝔸) :
    ‖c • fderiv 𝕜 (fun y : 𝔸 ↦ y ^ n) x‖ ≤ (n : ℝ) * ‖c‖ * ‖x‖ ^ (n - 1) := by
  rw [norm_smul, mul_comm (n : ℝ), mul_assoc]
  gcongr
  exact norm_fderiv_pow_le n x

end TauCeti
