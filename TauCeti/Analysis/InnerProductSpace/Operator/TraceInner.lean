/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace

/-!
# The real trace pairing on linear maps

For finite-dimensional inner product spaces over an `RCLike` field, `LinearMap.traceInner A B`
is the real part of the trace of `A.adjoint ∘ₗ B`. It is symmetric and real bilinear, and its
diagonal is the square of `TauCeti.UnitarilyInvariantSeminorm.frobenius`. Symmetry gives
additivity and real homogeneity in either argument from the corresponding left laws.
-/

public section

open scoped ComplexConjugate

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The real trace pairing of `A` and `B` is the real part of the trace of `A.adjoint ∘ₗ B`. -/
noncomputable def traceInner (A B : E →ₗ[𝕜] F) : ℝ :=
  RCLike.re (trace 𝕜 E (A.adjoint ∘ₗ B))

/-- The value of `traceInner` is the real part of the trace of the adjoint composition. -/
@[simp]
theorem traceInner_apply (A B : E →ₗ[𝕜] F) :
    traceInner A B = RCLike.re (trace 𝕜 E (A.adjoint ∘ₗ B)) :=
  (rfl)

/-- The real trace pairing `traceInner` is symmetric. -/
theorem traceInner_symmetric (A B : E →ₗ[𝕜] F) : traceInner A B = traceInner B A := by
  have hadj : (B.adjoint ∘ₗ A).adjoint = A.adjoint ∘ₗ B := by
    rw [adjoint_comp, adjoint_adjoint]
  rw [traceInner_apply, traceInner_apply, ← hadj, trace_adjoint, RCLike.conj_re]

/-- The real trace pairing `traceInner` is additive in its first argument. -/
theorem traceInner_add_left (A B C : E →ₗ[𝕜] F) :
    traceInner (A + B) C = traceInner A C + traceInner B C := by
  simp only [traceInner_apply, map_add, add_comp]

/-- The real trace pairing `traceInner` respects real scaling in its first argument,
where the scalar acts through the inclusion `ℝ → 𝕜`. -/
theorem traceInner_smul_left (A B : E →ₗ[𝕜] F) (r : ℝ) :
    traceInner ((r : 𝕜) • A) B = r * traceInner A B := by
  simp only [traceInner_apply, map_smulₛₗ, RCLike.conj_ofReal, smul_comp, RingHom.id_apply,
    smul_eq_mul, RCLike.re_ofReal_mul]

/-- The real trace pairing is additive in its second argument. -/
theorem traceInner_add_right (A B C : E →ₗ[𝕜] F) :
    traceInner A (B + C) = traceInner A B + traceInner A C := by
  rw [traceInner_symmetric A (B + C), traceInner_add_left, traceInner_symmetric B A,
    traceInner_symmetric C A]

/-- The real trace pairing respects real scaling in its second argument. -/
theorem traceInner_smul_right (A B : E →ₗ[𝕜] F) (r : ℝ) :
    traceInner A ((r : 𝕜) • B) = r * traceInner A B := by
  rw [traceInner_symmetric A ((r : 𝕜) • B), traceInner_smul_left, traceInner_symmetric B A]
/-- Pairing `A` with itself gives the square of its Frobenius seminorm. -/
theorem traceInner_self_eq_frobenius_sq (A : E →ₗ[𝕜] F) :
    traceInner A A = TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F A ^ 2 := by
  rw [traceInner_apply, ← TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_eq_re_trace]

end LinearMap
