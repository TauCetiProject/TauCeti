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

For a nondegenerate bilinear form `B` on a finite-dimensional space `V`, the trace `tr_B C` of a
bilinear map `C : V → V → W` is the contraction `∑ i, C (b' i) (b i)` along any basis `b` and its
`B`-dual basis `b'`. In a `B`-orthogonal basis it is `∑ i, B(e_i, e_i)⁻¹ C(e_i, e_i)`. If `C` is a
bilinear form, it is the trace of the endomorphism `S` with `B (S v) w = C v w`. Neither symmetry
nor positivity of `B` is assumed.

## Main definitions and results

* `LinearMap.BilinForm.traceOf`: the trace of a bilinear map with respect to a nondegenerate form.
* `LinearMap.BilinForm.traceOf_eq_sum_dualBasis`, `LinearMap.BilinForm.traceOf_eq_sum_inv_smul`: its
  value in a basis and the dual basis, and in an orthogonal basis.
* `LinearMap.BilinForm.traceOf_compr₂`: the trace commutes with a linear map applied to the values.
* `LinearMap.BilinForm.traceOf_eq_trace`: for a bilinear form, the trace is that of an endomorphism.
* `LinearMap.BilinForm.traceOf_linMulLin`: the trace of a product of two linear forms.
-/

public section

open Module

namespace LinearMap.BilinForm

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] (B : LinearMap.BilinForm K V)

/-- The **trace** `tr_B C` of a bilinear map `C : V → V → W` with respect to a nondegenerate form
`B` on `V`: the sum `∑ i, C (b' i) (b i)` along a basis `b` and its `B`-dual basis `b'`, for which
`B (b' i) (b j) = δ_ij`. It does not depend on the basis (`traceOf_eq_sum_dualBasis`), and is linear
in `C`. -/
noncomputable def traceOf (hB : B.Nondegenerate) : LinearMap.BilinMap K V W →ₗ[K] W :=
  ∑ i, LinearMap.applyₗ (finBasis K V i) ∘ₗ
    LinearMap.applyₗ (B.dualBasis hB (finBasis K V) i)

/-- In a basis `b` with `B`-dual basis `b'`, so that `B (b' i) (b j) = δ_ij`, the trace is
`tr_B C = ∑ i, C (b' i) (b i)`. -/
theorem traceOf_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (hB : B.Nondegenerate)
    (C : LinearMap.BilinMap K V W) (b : Basis ι K V) :
    B.traceOf hB C = ∑ i, C (B.dualBasis hB b i) (b i) := by
  simpa [traceOf] using sum_apply_dualBasis_eq C.flip hB (finBasis K V) b

/-- In a `B`-orthogonal basis, `tr_B C = ∑ i, B(e_i, e_i)⁻¹ C(e_i, e_i)`. -/
theorem traceOf_eq_sum_inv_smul {ι : Type*} [Fintype ι] (hB : B.Nondegenerate)
    (C : LinearMap.BilinMap K V W) (b : Basis ι K V) (hb : B.IsOrthoᵢ b) :
    B.traceOf hB C = ∑ i, (B (b i) (b i))⁻¹ • C (b i) (b i) := by
  classical
  simp [B.traceOf_eq_sum_dualBasis hB C b, dualBasis_apply_of_isOrthoᵢ hB b hb]

/-- The trace of a difference. The rewrite `map_sub` does not apply to `traceOf`, because its domain
carries the additive monoid structure of `BilinMap`, which agrees with the one underlying the
subtraction only after unfolding instances. -/
@[simp]
theorem traceOf_sub (hB : B.Nondegenerate) (C D : LinearMap.BilinMap K V W) :
    B.traceOf hB (C - D) = B.traceOf hB C - B.traceOf hB D :=
  map_sub (B.traceOf hB) C D

/-- The trace commutes with a linear map applied to the values of the bilinear map. -/
@[simp]
theorem traceOf_compr₂ {P : Type*} [AddCommGroup P] [Module K P] (hB : B.Nondegenerate)
    (C : LinearMap.BilinMap K V W) (f : W →ₗ[K] P) :
    B.traceOf hB (C.compr₂ f) = f (B.traceOf hB C) := by
  simp [B.traceOf_eq_sum_dualBasis hB _ (finBasis K V)]

/-- If `B (S v) w = C v w`, then the trace of `C` with respect to `B` is the trace of `S`. Such an
`S` is Mathlib's `LinearMap.BilinForm.symmCompOfNondegenerate`. -/
theorem traceOf_eq_trace (hB : B.Nondegenerate) {C : LinearMap.BilinForm K V} {S : V →ₗ[K] V}
    (h : ∀ v w, B (S v) w = C v w) : B.traceOf hB C = LinearMap.trace K V S := by
  rw [B.traceOf_eq_sum_dualBasis hB C (finBasis K V),
    ← sum_apply_dualBasis_eq_trace hB.flip (B.dualBasis hB (finBasis K V))]
  simp [dualBasis_flip_dualBasis, h]

/-- The trace of the product `(v, w) ↦ φ v * ψ w` of two linear forms is `φ a`, where `a` is the
vector with `ψ = B(a, ·)`. -/
theorem traceOf_linMulLin (hB : B.Nondegenerate) {φ ψ : V →ₗ[K] K} {a : V}
    (h : ∀ w, B a w = ψ w) : B.traceOf hB (linMulLin φ ψ) = φ a := by
  rw [B.traceOf_eq_trace hB (S := φ.smulRight a) fun v w ↦ by simp [h], LinearMap.trace_smulRight]

/-- The trace is natural under linear equivalences: if `e` carries `B` to `B'` and `C` to `C'`, then
the trace of `C'` with respect to `B'` is the trace of `C` with respect to `B`. -/
theorem traceOf_eq_of_linearEquiv {V' : Type*} [AddCommGroup V'] [Module K V']
    [FiniteDimensional K V'] {B' : LinearMap.BilinForm K V'} (e : V ≃ₗ[K] V')
    (hB : B.Nondegenerate) (hB' : B'.Nondegenerate) (h : ∀ v w, B' (e v) (e w) = B v w)
    {C : LinearMap.BilinMap K V W} {C' : LinearMap.BilinMap K V' W}
    (hC : ∀ v w, C' (e v) (e w) = C v w) : B'.traceOf hB' C' = B.traceOf hB C := by
  let b := finBasis K V
  have hdual : ⇑(B'.dualBasis hB' (b.map e)) = fun i ↦ e (B.dualBasis hB b i) :=
    (B'.dualBasis_eq_iff hB' (b.map e) _).mpr fun i j ↦ by
      rw [Basis.map_apply, h, apply_dualBasis_left]
  rw [B'.traceOf_eq_sum_dualBasis hB' C' (b.map e), B.traceOf_eq_sum_dualBasis hB C b, hdual]
  simp only [Basis.map_apply, hC]

/-- The trace of `B` with respect to itself is the dimension. -/
@[simp]
theorem traceOf_self (hB : B.Nondegenerate) : B.traceOf hB B = finrank K V := by
  rw [B.traceOf_eq_trace hB (S := LinearMap.id) (by simp), LinearMap.trace_id]

end LinearMap.BilinForm
