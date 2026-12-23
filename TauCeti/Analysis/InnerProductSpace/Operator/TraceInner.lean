/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace

/-!
# The real trace pairing on linear maps

For finite-dimensional inner product spaces over an `RCLike` field, `LinearMap.traceInner A B`
is the real part of the trace of `A.adjoint ∘ₗ B`. It is symmetric and real bilinear, and its
diagonal is the square of `TauCeti.UnitarilyInvariantSeminorm.frobenius`.
Over `ℝ`, `LinearMap.traceInner_eq_hilbertSchmidtInner` identifies this pairing with
`ContinuousLinearMap.hilbertSchmidtInner`.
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
theorem traceInner_def (A B : E →ₗ[𝕜] F) :
    traceInner A B = RCLike.re (trace 𝕜 E (A.adjoint ∘ₗ B)) := by
  rw [traceInner]

/-- The real trace pairing `traceInner` is commutative. -/
theorem traceInner_comm (A B : E →ₗ[𝕜] F) : traceInner A B = traceInner B A := by
  have hadj : (B.adjoint ∘ₗ A).adjoint = A.adjoint ∘ₗ B := by
    rw [adjoint_comp, adjoint_adjoint]
  rw [traceInner_def, traceInner_def, ← hadj, trace_adjoint, RCLike.conj_re]

/-- The real trace pairing `traceInner` is additive in its first argument. -/
@[simp] theorem traceInner_add_left (A B C : E →ₗ[𝕜] F) :
    traceInner (A + B) C = traceInner A C + traceInner B C := by
  simp only [traceInner_def, map_add, add_comp]

/-- The real trace pairing `traceInner` respects real scaling in its first argument,
where the scalar acts through the inclusion `ℝ → 𝕜`. -/
@[simp] theorem traceInner_smul_left (A B : E →ₗ[𝕜] F) (r : ℝ) :
    traceInner ((r : 𝕜) • A) B = r * traceInner A B := by
  simp only [traceInner_def, map_smulₛₗ, RCLike.conj_ofReal, smul_comp, RingHom.id_apply,
    smul_eq_mul, RCLike.re_ofReal_mul]

/-- The real trace pairing is additive in its second argument. -/
@[simp] theorem traceInner_add_right (A B C : E →ₗ[𝕜] F) :
    traceInner A (B + C) = traceInner A B + traceInner A C := by
  rw [traceInner_comm A (B + C), traceInner_add_left, traceInner_comm B A,
    traceInner_comm C A]

/-- The real trace pairing respects real scaling in its second argument. -/
@[simp] theorem traceInner_smul_right (A B : E →ₗ[𝕜] F) (r : ℝ) :
    traceInner A ((r : 𝕜) • B) = r * traceInner A B := by
  rw [traceInner_comm A ((r : 𝕜) • B), traceInner_smul_left, traceInner_comm B A]

/-- The real trace pairing with zero in its first argument vanishes. -/
@[simp] theorem traceInner_zero_left (A : E →ₗ[𝕜] F) : traceInner 0 A = 0 := by
  simp only [traceInner_def, map_zero, zero_comp]

/-- The real trace pairing with zero in its second argument vanishes. -/
@[simp] theorem traceInner_zero_right (A : E →ₗ[𝕜] F) : traceInner A 0 = 0 := by
  rw [traceInner_comm, traceInner_zero_left]

/-- Negating the first argument negates the real trace pairing. -/
@[simp] theorem traceInner_neg_left (A B : E →ₗ[𝕜] F) : traceInner (-A) B = -traceInner A B := by
  simp only [traceInner_def, map_neg, neg_comp]

/-- Negating the second argument negates the real trace pairing. -/
@[simp] theorem traceInner_neg_right (A B : E →ₗ[𝕜] F) : traceInner A (-B) = -traceInner A B := by
  rw [traceInner_comm A (-B), traceInner_neg_left, traceInner_comm B A]

/-- The real trace pairing distributes over subtraction in its first argument. -/
@[simp] theorem traceInner_sub_left (A B C : E →ₗ[𝕜] F) :
    traceInner (A - B) C = traceInner A C - traceInner B C := by
  simp only [sub_eq_add_neg, traceInner_add_left, traceInner_neg_left]

/-- The real trace pairing distributes over subtraction in its second argument. -/
@[simp] theorem traceInner_sub_right (A B C : E →ₗ[𝕜] F) :
    traceInner A (B - C) = traceInner A B - traceInner A C := by
  simp only [sub_eq_add_neg, traceInner_add_right, traceInner_neg_right]

/-- Pairing `A` with itself gives the square of its Frobenius seminorm. -/
@[simp] theorem traceInner_self_eq_sq_frobenius (A : E →ₗ[𝕜] F) :
    traceInner A A = TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F A ^ 2 := by
  rw [traceInner_def, ← TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_eq_re_trace]

/-- The real trace pairing of a linear isometry with itself is the dimension of its domain. -/
theorem _root_.LinearIsometry.traceInner_self (V : E →ₗᵢ[𝕜] F) :
    traceInner V.toLinearMap V.toLinearMap = Module.finrank 𝕜 E := by
  rw [traceInner_def, LinearIsometry.adjoint_comp_self', trace_id, RCLike.natCast_re]

/-- The real trace pairing agrees with the Hilbert–Schmidt inner product. -/
theorem traceInner_eq_hilbertSchmidtInner {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A B : E →ₗ[ℝ] F) :
    traceInner A B = A.toContinuousLinearMap.hilbertSchmidtInner B.toContinuousLinearMap := by
  let b := stdOrthonormalBasis ℝ E
  rw [traceInner_def, trace_adjoint_comp_eq_sum_inner b A B, RCLike.re_to_real,
    ContinuousLinearMap.hilbertSchmidtInner_eq_sum _ _ b]
  simp only [LinearMap.coe_toContinuousLinearMap']

end LinearMap
