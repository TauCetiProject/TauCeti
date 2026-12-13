/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.RCLike.Basic

import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# The exponential of a scalar multiple of an idempotent

If an element `x` of a complete normed algebra over `ℝ` or `ℂ` satisfies `x * x = c • x` for a
nonzero scalar `c`, then `c⁻¹ • x` is idempotent, and the exponential of `z • x` is
`1 + ((exp (c * z) - 1) / c) • x`. A square matrix of rank one satisfies `x * x = c • x` with
`c` its trace; the generator of a continuous-time Markov chain on two states is an example.

## Main statements

* `NormedSpace.exp_smul_of_mul_self_eq_smul`: if `x * x = c • x` with `c ≠ 0`, then
  `exp (z • x) = 1 + ((exp (c * z) - 1) / c) • x`.
-/

public section

open NormedSpace

namespace NormedSpace

variable {𝕂 𝔸 : Type*} [RCLike 𝕂] [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸]

/-- If `x * x = c • x` for a nonzero scalar `c`, then
`exp (z • x) = 1 + ((exp (c * z) - 1) / c) • x` for every scalar `z`. -/
theorem exp_smul_of_mul_self_eq_smul {x : 𝔸} {c : 𝕂} (hc : c ≠ 0) (hx : x * x = c • x)
    (z : 𝕂) : exp (z • x) = 1 + ((exp (c * z) - 1) / c) • x := by
  have he : IsIdempotentElem (c⁻¹ • x) := by
    rw [IsIdempotentElem, smul_mul_smul_comm, hx, smul_smul, mul_assoc, inv_mul_cancel₀ hc,
      mul_one]
  have hzx : z • x = (c * z) • (c⁻¹ • x) := by
    rw [smul_smul, mul_comm c z, mul_assoc, mul_inv_cancel₀ hc, mul_one]
  rw [hzx, he.exp_smul, smul_smul, div_eq_mul_inv, sub_mul, one_mul, sub_smul]
  abel

end NormedSpace
