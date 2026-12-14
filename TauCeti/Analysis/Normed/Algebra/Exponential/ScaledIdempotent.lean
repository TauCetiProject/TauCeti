/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# The exponential of a scalar multiple of an idempotent

If an element `x` of a normed algebra over `ℝ` or `ℂ` satisfies `x * x = c • x` for a
nonzero scalar `c`, then `c⁻¹ • x` is idempotent, and the exponential of `z • x` is
`1 + ((exp (c * z) - 1) / c) • x`. A square matrix of rank one satisfies `x * x = c • x` with
`c` its trace; the generator of a continuous-time Markov chain on two states with at least one
positive rate is an example.

## Main statements

* `NormedSpace.exp_smul_of_mul_self_eq_smul`: if `x * x = c • x` with `c ≠ 0`, then
  `exp (z • x) = 1 + ((exp (c * z) - 1) / c) • x`.
-/

public section

open NormedSpace
open scoped Nat

namespace NormedSpace

variable {𝕂 𝔸 : Type*} [NontriviallyNormedField 𝕂] [CharZero 𝕂] [ContinuousSMul ℚ 𝕂]
  [CompleteSpace 𝕂] [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]

/-- If `x * x = c • x` for a nonzero scalar `c`, then
`exp (z • x) = 1 + ((exp (c * z) - 1) / c) • x` for every scalar `z`. -/
theorem exp_smul_of_mul_self_eq_smul {x : 𝔸} {c : 𝕂} (hc : c ≠ 0) (hx : x * x = c • x)
    (z : 𝕂) : exp (z • x) = 1 + ((exp (c * z) - 1) / c) • x := by
  have he : IsIdempotentElem (c⁻¹ • x) := by
    rw [IsIdempotentElem, smul_mul_smul_comm, hx, smul_smul, mul_assoc, inv_mul_cancel₀ hc,
      mul_one]
  have hzx : z • x = (c * z) • (c⁻¹ • x) := by
    rw [smul_smul, mul_comm c z, mul_assoc, mul_inv_cancel₀ hc, mul_one]
  have hs : HasSum (fun n : ℕ ↦ (n !⁻¹ : 𝕂) • (z • x) ^ n)
      (exp (c * z) • (c⁻¹ • x) + (1 - c⁻¹ • x)) := by
    have hf : (fun n : ℕ ↦ (n !⁻¹ : 𝕂) • (z • x) ^ n) = fun n ↦
        ((n !⁻¹ : 𝕂) • (c * z) ^ n) • (c⁻¹ • x) + if n = 0 then 1 - c⁻¹ • x else 0 := by
      funext n
      rcases n with _ | n
      · simp
      · rw [hzx, smul_pow, he.pow_succ_eq, ite_eq_right n.succ_ne_zero, add_zero, smul_assoc]
    rw [hf]
    exact ((exp_series_hasSum_exp' (𝕂 := 𝕂) (c * z)).smul_const (c⁻¹ • x)).add
      (hasSum_ite_eq 0 (1 - c⁻¹ • x))
  rw [congrFun (exp_eq_tsum 𝕂) (z • x), hs.tsum_eq, smul_smul,
    div_eq_mul_inv, sub_mul, one_mul, sub_smul]
  abel

end NormedSpace
