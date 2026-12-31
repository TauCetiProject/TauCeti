/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Topology.Algebra.Module.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.HilbertSchmidt

/-!
# The Hilbert–Schmidt pairing as a trace

For continuous linear maps `A` and `B` from a finite-dimensional inner product space to a Hilbert
space over `ℝ` or `ℂ`, the Hilbert–Schmidt pairing of `A` and `B` is the trace `tr (A† B)`. This
file records its expansion in an orthonormal basis, its value `‖A‖_HS²` on the diagonal, and the
Cauchy–Schwarz inequality, for the bundled trace `TauCeti.traceCLM` and the Hilbert–Schmidt norm
`ContinuousLinearMap.hilbertSchmidtNorm`.

The diagonal value and the Cauchy–Schwarz inequality are the finite-dimensional cases of
`ContinuousLinearMap.trace_adjoint_comp_self` and `ContinuousLinearMap.norm_trace_comp_le`, which
concern the trace `ContinuousLinearMap.trace` of trace-class operators and assume that `A` and `B`
are Hilbert–Schmidt. With a finite-dimensional source that is automatic, and the trace is the
algebraic one. The corresponding statements for linear maps between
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

/-- An operator with a finite-dimensional source is Hilbert–Schmidt. -/
private theorem mem_hilbertSchmidt_of_finiteDimensional (A : E →L[𝕜] F) :
    A ∈ ((OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge E F).finiteSubmodule := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  exact (OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff A b).2
    (A.hilbertSchmidtEnergy_ne_top b)

/-- The trace of `A† A` is the square of the Hilbert–Schmidt norm of `A`. -/
theorem traceCLM_adjoint_comp_self (A : E →L[𝕜] F) :
    traceCLM 𝕜 E (adjoint A ∘L A) = ((A.hilbertSchmidtNorm ^ 2 : ℝ) : 𝕜) := by
  rw [traceCLM_apply, ← trace_eq_linearMap_trace,
    trace_adjoint_comp_self A.mem_hilbertSchmidt_of_finiteDimensional]

/-- **Cauchy–Schwarz for the Hilbert–Schmidt pairing**: `‖tr (A† B)‖ ≤ ‖A‖_HS ‖B‖_HS`. -/
theorem norm_traceCLM_adjoint_comp_le (A B : E →L[𝕜] F) :
    ‖traceCLM 𝕜 E (adjoint A ∘L B)‖ ≤ A.hilbertSchmidtNorm * B.hilbertSchmidtNorm := by
  rw [traceCLM_apply, ← trace_eq_linearMap_trace, ← A.hilbertSchmidtNorm_adjoint]
  exact norm_trace_comp_le
    (OperatorIdealFamily.adjoint_mem_hilbertSchmidt A.mem_hilbertSchmidt_of_finiteDimensional)
    B.mem_hilbertSchmidt_of_finiteDimensional

end ContinuousLinearMap
