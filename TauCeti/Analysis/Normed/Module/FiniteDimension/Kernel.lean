/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Semicontinuity of the dimension of the kernel

For a finite-dimensional space `E` over a complete nontrivially normed field, the dimension of the
kernel of a continuous linear map `T : E →L[𝕜] F` is an upper semicontinuous function of `T`: the
maps with `dim ker T ≤ k` form an open set. By rank-nullity this is the lower semicontinuity of the
rank, which Mathlib states as `isOpen_setOfPred_nat_le_rank`.

## Main results

* `ContinuousLinearMap.isOpen_setOf_finrank_ker_le`: the continuous linear maps out of a
  finite-dimensional space with kernel of dimension at most `k` form an open set.
-/

public section

open Module

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- For finite-dimensional `E`, the continuous linear maps `E →L[𝕜] F` with **kernel of dimension at
most `k`** form an open set. -/
theorem isOpen_setOf_finrank_ker_le (k : ℕ) :
    IsOpen {T : E →L[𝕜] F | finrank 𝕜 (LinearMap.ker (T : E →ₗ[𝕜] F)) ≤ k} := by
  -- By rank-nullity these are the maps of rank at least `dim E - k`.
  have h (T : E →L[𝕜] F) : finrank 𝕜 (LinearMap.ker (T : E →ₗ[𝕜] F)) ≤ k ↔
      ((finrank 𝕜 E - k : ℕ) : Cardinal) ≤ (T : E →ₗ[𝕜] F).rank := by
    rw [LinearMap.rank, ← finrank_eq_rank, Nat.cast_le]
    have := LinearMap.finrank_range_add_finrank_ker (T : E →ₗ[𝕜] F)
    omega
  simpa only [h] using isOpen_setOfPred_nat_le_rank (finrank 𝕜 E - k)

end ContinuousLinearMap
