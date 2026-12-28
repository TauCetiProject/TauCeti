/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Convex.Sequence.LogConvex

/-!
# Norms along the orbits of a normal operator

For a normal bounded operator `A` on a Hilbert space and a vector `x`, the sequence `‖Aᵏ x‖` is
log-convex, `‖Aᵏ⁺¹ x‖² ≤ ‖Aᵏ x‖ ‖Aᵏ⁺² x‖`: the left-hand side is `⟪Aᵏ x, A† Aᵏ⁺¹ x⟫`, and
`‖A† y‖ = ‖A y‖` for every `y`. Hence the ratios of consecutive terms do not decrease, and
`‖A x‖ᵐ⁺¹ ≤ ‖Aᵐ⁺¹ x‖ ‖x‖ᵐ`. For a general operator only bounds of `‖Aᵐ x‖` from above by powers of
`‖A‖` are available; the lower bound here is what makes the approximation numbers of `Aᵐ` the
`m`-th powers of those of `A`.

## Main results

* `IsStarNormal.sq_norm_pow_succ_apply_le`: log-convexity of `‖Aᵏ x‖` in `k`.
* `IsStarNormal.norm_apply_pow_succ_le`: `‖A x‖ᵐ⁺¹ ≤ ‖Aᵐ⁺¹ x‖ ‖x‖ᵐ`.
-/

public section

namespace IsStarNormal

open ContinuousLinearMap
open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] {A : E →L[𝕜] E}

/-- The norms along an orbit of a normal operator are log-convex:
`‖Aᵏ⁺¹ x‖² ≤ ‖Aᵏ x‖ ‖Aᵏ⁺² x‖`. -/
theorem sq_norm_pow_succ_apply_le (hA : IsStarNormal A) (x : E) (k : ℕ) :
    ‖(A ^ (k + 1)) x‖ ^ 2 ≤ ‖(A ^ k) x‖ * ‖(A ^ (k + 2)) x‖ := by
  have h1 : (A ^ (k + 1)) x = A ((A ^ k) x) := by rw [pow_succ', mul_def, comp_apply]
  have h2 : (A ^ (k + 2)) x = A ((A ^ (k + 1)) x) := by rw [pow_succ', mul_def, comp_apply]
  rw [h2, isStarNormal_iff_norm_eq_adjoint.1 hA, sq, ← inner_self_eq_norm_mul_norm (𝕜 := 𝕜)]
  nth_rw 1 [h1]
  rw [← adjoint_inner_right]
  exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)

/-- A normal operator satisfies `‖A x‖ᵐ⁺¹ ≤ ‖Aᵐ⁺¹ x‖ ‖x‖ᵐ`. -/
theorem norm_apply_pow_succ_le (hA : IsStarNormal A) (x : E) (m : ℕ) :
    ‖A x‖ ^ (m + 1) ≤ ‖(A ^ (m + 1)) x‖ * ‖x‖ ^ m := by
  have h := TauCeti.pow_le_mul_pow_mul_pow_of_sq_le_mul
    (a := fun k ↦ ‖(A ^ k) x‖) (c := 1) (k := m + 1) zero_le_one
    (norm_nonneg _) (norm_nonneg _) (fun j hj _ ↦ by
      cases j with
      | zero => exact (lt_irrefl _ hj).elim
      | succ j => simpa only [one_mul, Nat.succ_sub_one] using hA.sq_norm_pow_succ_apply_le x j)
    (Nat.succ_pos m)
  simpa [mul_comm] using h

end IsStarNormal
