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
-/

public section

open Module

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (B : LinearMap.BilinForm K V)

/-- The **trace** `tr_B C` of a bilinear form `C` with respect to a nondegenerate form `B`:
the trace of the endomorphism `S` with `B (S v) w = C v w`, which is Mathlib's
`LinearMap.BilinForm.symmCompOfNondegenerate`. It is linear in `C`. -/
noncomputable def traceOf (hB : B.Nondegenerate) : LinearMap.BilinForm K V →ₗ[K] K :=
  LinearMap.trace K V ∘ₗ LinearMap.llcomp K V (Dual K V) V (B.toDual hB).symm.toLinearMap

/-- The defining formula of the trace with respect to `B`. -/
theorem traceOf_apply (hB : B.Nondegenerate) (C : LinearMap.BilinForm K V) :
    B.traceOf hB C = LinearMap.trace K V (C.symmCompOfNondegenerate B hB) :=
  (rfl)

/-- If `B (S v) w = C v w`, then the trace of `C` with respect to `B` is the trace of `S`. -/
theorem traceOf_eq_trace (hB : B.Nondegenerate) {C : LinearMap.BilinForm K V} {S : V →ₗ[K] V}
    (h : ∀ v w, B (S v) w = C v w) : B.traceOf hB C = LinearMap.trace K V S := by
  rw [traceOf_apply]
  congr 1
  refine LinearMap.ext fun v ↦ sub_eq_zero.1 (hB.1 _ fun w ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, symmCompOfNondegenerate_left_apply, h, sub_self]

/-- The trace of `B` with respect to itself is the dimension. -/
@[simp]
theorem traceOf_self (hB : B.Nondegenerate) : B.traceOf hB B = finrank K V := by
  rw [B.traceOf_eq_trace hB (S := LinearMap.id) (by simp), LinearMap.trace_id]

/-- In a basis `b` with `B`-dual basis `b'`, so that `B (b' i) (b j) = δ_ij`, the trace is
`tr_B C = ∑ i, C (b' i) (b i)`. -/
theorem traceOf_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (hB : B.Nondegenerate)
    (C : LinearMap.BilinForm K V) (b : Basis ι K V) :
    B.traceOf hB C = ∑ i, C (B.dualBasis hB b i) (b i) := by
  rw [traceOf_apply, ← sum_apply_dualBasis_eq_trace hB.flip (B.dualBasis hB b)]
  simp [dualBasis_flip_dualBasis]

/-- In a `B`-orthogonal basis, `tr_B C = ∑ i, C(e_i, e_i) / B(e_i, e_i)`. -/
theorem traceOf_eq_sum_div {ι : Type*} [Fintype ι] (hB : B.Nondegenerate)
    (C : LinearMap.BilinForm K V) (b : Basis ι K V) (hb : B.IsOrthoᵢ b) :
    B.traceOf hB C = ∑ i, C (b i) (b i) / B (b i) (b i) := by
  classical
  simp [B.traceOf_eq_sum_dualBasis hB C b, dualBasis_apply_of_isOrthoᵢ hB b hb, div_eq_inv_mul]

end LinearMap.BilinForm
