/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Eigenvalues of a Gram operator

For a bounded operator `J` between Hilbert spaces, the eigenvalue of the Gram operator `J† J` at a
unit eigenvector `v` is `‖J v‖ ^ 2`
(`ContinuousLinearMap.eq_norm_sq_of_adjoint_apply_apply_eq_smul`).
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The eigenvalue of `J† J` at a unit eigenvector `v` is `‖J v‖ ^ 2`. -/
theorem eq_norm_sq_of_adjoint_apply_apply_eq_smul (J : E →L[𝕜] F) {v : E} (hv : ‖v‖ = 1) {z : 𝕜}
    (hz : adjoint J (J v) = z • v) : z = (‖J v‖ ^ 2 : ℝ) := by
  have h := inner_product_apply_eigenvector (T := (adjoint J ∘L J).toLinearMap) hz
  simpa [adjoint_inner_right, inner_self_eq_norm_sq_to_K, hv] using h.symm

end ContinuousLinearMap
