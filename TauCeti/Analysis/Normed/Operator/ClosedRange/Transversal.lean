/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.ClosedRange
import Mathlib.Analysis.Normed.Module.Complemented
import TauCeti.LinearAlgebra.Projection

/-!
# Closed-range operators on a hyperplane transversal to the kernel

A closed-range operator `T` between Banach spaces is bounded below on every topological complement
of its kernel (`ContinuousLinearMap.exists_norm_le_mul_norm_of_mem`). When the kernel is a line, the
kernel of a continuous functional `ℓ` that does not vanish on that line is such a complement. This
file records the resulting estimate
(`ContinuousLinearMap.exists_norm_le_mul_norm_of_finrank_ker_eq_one`): `‖x‖ ≤ C * ‖T x‖` whenever
`ℓ x = 0`.

This is the form in which the estimate is used when the kernel is spanned by an infinitesimal
symmetry of a nonlinear equation, and `ℓ x = 0` is a slice condition fixing the symmetry.
-/

public section

namespace ContinuousLinearMap

open Submodule

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **A closed-range operator with one-dimensional kernel is bounded below on a hyperplane
transversal to the kernel.** If `ker T` has dimension one and the continuous functional `ℓ` does not
vanish at some `v ∈ ker T`, there is a constant `C > 0` with `‖x‖ ≤ C * ‖T x‖` whenever
`ℓ x = 0`. -/
theorem exists_norm_le_mul_norm_of_finrank_ker_eq_one (T : E →L[𝕜] F)
    (hclosed : IsClosed (T.range : Set F)) (hker : Module.finrank 𝕜 T.ker = 1) {ℓ : E →L[𝕜] 𝕜}
    {v : E} (hv : v ∈ T.ker) (hℓ : ℓ v ≠ 0) :
    ∃ C > 0, ∀ x, ℓ x = 0 → ‖x‖ ≤ C * ‖T x‖ := by
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hker hv fun h0 ↦ hℓ (by simp [h0])
  -- After rescaling, `ℓ` takes the value one at `v`, so its kernel complements the line `ker T`.
  have hcompl : IsCompl T.ker ℓ.ker := by
    have h := LinearMap.isCompl_span_singleton_ker (f := (ℓ v)⁻¹ • (ℓ : E →ₗ[𝕜] 𝕜)) (v := v)
      (by simp [hℓ])
    rwa [← hspan, LinearMap.ker_smul _ _ (inv_ne_zero hℓ)] at h
  obtain ⟨C, hC, hbound⟩ := T.exists_norm_le_mul_norm_of_mem hclosed
    (hcompl.isTopCompl_of_isClosed T.isClosed_ker ℓ.isClosed_ker)
  exact ⟨C, hC, fun x hx ↦ hbound x (LinearMap.mem_ker.2 hx)⟩

end ContinuousLinearMap
