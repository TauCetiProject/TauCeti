/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Topology.Algebra.Module.Trace
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The Hilbert–Schmidt pairing as a trace

For continuous linear maps `A` and `B` from a finite-dimensional inner product space to a Hilbert
space over `ℝ` or `ℂ`, the Hilbert–Schmidt pairing of `A` and `B` is the trace `tr (A† B)`. This
file records its expansion in an orthonormal basis, its value `‖A‖_HS²` on the diagonal, and the
Cauchy–Schwarz inequality, for the bundled trace `TauCeti.traceCLM` and the Hilbert–Schmidt norm
`ContinuousLinearMap.hilbertSchmidtNorm`. The corresponding statements for linear maps between
finite-dimensional spaces and the Frobenius seminorm are
`LinearMap.trace_adjoint_comp_eq_sum_inner`,
`TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_eq_trace` and
`TauCeti.UnitarilyInvariantSeminorm.norm_trace_adjoint_comp_le`.

## Main statements

* `ContinuousLinearMap.traceCLM_adjoint_comp_eq_sum_inner`: `tr (A† B) = ∑ᵢ ⟪A bᵢ, B bᵢ⟫` for every
  orthonormal basis `(bᵢ)`.
* `ContinuousLinearMap.traceCLM_adjoint_comp_self`: `tr (A† A) = ‖A‖_HS²`.
* `ContinuousLinearMap.norm_traceCLM_adjoint_comp_le`: `‖tr (A† B)‖ ≤ ‖A‖_HS ‖B‖_HS`.
-/

public section

open TauCeti
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [CompleteSpace F]

/-- The trace of `A† B` is `∑ᵢ ⟪A bᵢ, B bᵢ⟫` for every orthonormal basis `(bᵢ)` of the source. -/
theorem traceCLM_adjoint_comp_eq_sum_inner {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 E)
    (A B : E →L[𝕜] F) : traceCLM 𝕜 E (adjoint A ∘L B) = ∑ i, ⟪A (b i), B (b i)⟫_𝕜 := by
  rw [traceCLM_apply, LinearMap.trace_eq_sum_inner _ b]
  simp only [coe_coe, comp_apply, adjoint_inner_right]

/-- The trace of `A† A` is the square of the Hilbert–Schmidt norm of `A`. -/
theorem traceCLM_adjoint_comp_self (A : E →L[𝕜] F) :
    traceCLM 𝕜 E (adjoint A ∘L A) = ((A.hilbertSchmidtNorm ^ 2 : ℝ) : 𝕜) := by
  rw [traceCLM_adjoint_comp_eq_sum_inner (stdOrthonormalBasis 𝕜 E),
    sq_hilbertSchmidtNorm_eq_sum _ (stdOrthonormalBasis 𝕜 E), RCLike.ofReal_sum]
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]

/-- **Cauchy–Schwarz for the Hilbert–Schmidt pairing**: `‖tr (A† B)‖ ≤ ‖A‖_HS ‖B‖_HS`. -/
theorem norm_traceCLM_adjoint_comp_le (A B : E →L[𝕜] F) :
    ‖traceCLM 𝕜 E (adjoint A ∘L B)‖ ≤ A.hilbertSchmidtNorm * B.hilbertSchmidtNorm := by
  have h (T : E →L[𝕜] F) :
      T.hilbertSchmidtNorm = √(∑ i, ‖T (stdOrthonormalBasis 𝕜 E i)‖ ^ 2) := by
    rw [← sq_hilbertSchmidtNorm_eq_sum, Real.sqrt_sq T.hilbertSchmidtNorm_nonneg]
  rw [traceCLM_adjoint_comp_eq_sum_inner (stdOrthonormalBasis 𝕜 E), h A, h B]
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_inner_le_norm _ _)).trans
    (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)

end ContinuousLinearMap
