/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis

/-!
# Traces with respect to a nondegenerate bilinear form

For a nondegenerate bilinear form `B` on a finite-dimensional space, the trace `tr_B C` of a second
form `C` is the trace of the endomorphism `S` with `B (S v) w = C v w`. In a `B`-orthogonal basis it
is `∑ i, C(e_i, e_i) / B(e_i, e_i)`. Neither symmetry nor positivity of `B` is assumed.

## Main definitions and results

* `LinearMap.BilinForm.traceOf`: the trace of a bilinear form with respect to a nondegenerate one.
* `LinearMap.BilinForm.traceOf_eq_sum_dualBasis`, `LinearMap.BilinForm.traceOf_eq_sum_div`: its
  value in a basis and the dual basis, and in an orthogonal basis.
* `LinearMap.BilinForm.trace_eq_of_isAdjointPair`: endomorphisms adjoint for a nondegenerate form
  have the same trace.
-/

public section

open Module

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : LinearMap.BilinForm K V}

/-- The **metric trace** `tr_B C` of a bilinear form `C` with respect to a nondegenerate form `B`:
the trace of the endomorphism `S` with `B (S v) w = C v w`. -/
noncomputable def traceOf (hB : B.Nondegenerate) : LinearMap.BilinForm K V →ₗ[K] K :=
  LinearMap.trace K V ∘ₗ LinearMap.llcomp K V (Dual K V) V (B.toDual hB).symm.toLinearMap

theorem traceOf_apply (hB : B.Nondegenerate) (C : LinearMap.BilinForm K V) :
    traceOf hB C = LinearMap.trace K V ((B.toDual hB).symm.toLinearMap ∘ₗ C) :=
  (rfl)

/-- If `B (S v) w = C v w`, then the metric trace of `C` is the trace of `S`. -/
theorem traceOf_eq_trace (hB : B.Nondegenerate) {C : LinearMap.BilinForm K V} {S : V →ₗ[K] V}
    (h : ∀ v w, B (S v) w = C v w) : traceOf hB C = LinearMap.trace K V S := by
  rw [traceOf_apply]
  congr 1
  ext v
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_eq]
  ext w
  exact (h v w).symm

/-- The metric trace of the form itself is the dimension. -/
@[simp]
theorem traceOf_self (hB : B.Nondegenerate) : traceOf hB B = finrank K V := by
  rw [traceOf_eq_trace hB (S := LinearMap.id) fun _ _ ↦ rfl, LinearMap.trace_id]

/-- In a basis `b` with `B`-dual basis `b'`, so that `B (b' i) (b j) = δ_ij`, the trace is
`tr_B C = ∑ i, C (b' i) (b i)`. -/
theorem traceOf_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (hB : B.Nondegenerate)
    (C : LinearMap.BilinForm K V) (b : Basis ι K V) :
    traceOf hB C = ∑ i, C (B.dualBasis hB b i) (b i) := by
  rw [traceOf_apply, LinearMap.trace_eq_matrix_trace K (B.dualBasis hB b)]
  simp [Matrix.trace, LinearMap.toMatrix_apply, ← toDual_def hB]

/-- In a `B`-orthogonal basis, `tr_B C = ∑ i, C(e_i, e_i) / B(e_i, e_i)`. -/
theorem traceOf_eq_sum_div {ι : Type*} [Fintype ι] (hB : B.Nondegenerate)
    (C : LinearMap.BilinForm K V) (b : Basis ι K V) (hb : B.IsOrthoᵢ b) :
    traceOf hB C = ∑ i, C (b i) (b i) / B (b i) (b i) := by
  classical
  have hdual : ⇑(B.dualBasis hB b) = fun i ↦ (B (b i) (b i))⁻¹ • b i := by
    refine (B.dualBasis_eq_iff hB b _).2 fun i j ↦ ?_
    rcases eq_or_ne j i with rfl | hij
    · simp [inv_mul_cancel₀ (hb.not_isOrtho_basis_self_of_separatingLeft hB.1 j)]
    · simp [LinearMap.isOrthoᵢ_def.1 hb i j hij.symm, hij]
  simp [traceOf_eq_sum_dualBasis hB C b, hdual, div_eq_inv_mul]

/-- Endomorphisms adjoint for a nondegenerate form have the same trace. -/
theorem trace_eq_of_isAdjointPair (hB : B.Nondegenerate) {S T : V →ₗ[K] V}
    (h : IsAdjointPair B B S T) : LinearMap.trace K V S = LinearMap.trace K V T := by
  classical
  let b := finBasis K V
  rw [LinearMap.trace_eq_matrix_trace K (B.dualBasis hB b), ← sum_apply_dualBasis_eq_trace hB b T]
  simp [Matrix.trace, LinearMap.toMatrix_apply, dualBasis_repr_apply, h _ _]

end LinearMap.BilinForm
