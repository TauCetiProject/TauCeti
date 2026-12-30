/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Trace.Basic
import TauCeti.LinearAlgebra.Trace.Prod

/-!
# The trace with respect to a warped sum of bilinear forms

On `A × C`, identified with `V` by a linear equivalence, let `B` be the orthogonal sum
`B₁ + c B₂` of nondegenerate forms, with `c ≠ 0`. The trace with respect to `B` of a bilinear form
that is also a sum of forms `C₁` on `A` and `C₂` on `C` is `tr_{B₁} C₁ + c⁻¹ tr_{B₂} C₂`. This is
the algebra behind the scalar curvature of products and warped products, where `c` is the square of
the warping function.

## Main results

* `LinearMap.BilinForm.traceOf_eq_add_of_linearEquiv_prod`: the trace formula.
-/

public section

namespace LinearMap.BilinForm

/-- Let the linear equivalence `e : V ≃ A × C` carry `B` to the orthogonal sum `B₁ + c B₂`, with
`c ≠ 0`, and `D` to the sum `D₁ + D₂`. Then `tr_B D = tr_{B₁} D₁ + c⁻¹ tr_{B₂} D₂`. -/
theorem traceOf_eq_add_of_linearEquiv_prod {K V A C : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    (e : V ≃ₗ[K] A × C) {B D : LinearMap.BilinForm K V} {B₁ D₁ : LinearMap.BilinForm K A}
    {B₂ D₂ : LinearMap.BilinForm K C} {c : K} (hc : c ≠ 0)
    (hB : B.Nondegenerate) (hB₁ : B₁.Nondegenerate) (hB₂ : B₂.Nondegenerate)
    (h : ∀ v w, B v w = B₁ (e v).1 (e w).1 + c * B₂ (e v).2 (e w).2)
    (hD : ∀ v w, D v w = D₁ (e v).1 (e w).1 + D₂ (e v).2 (e w).2) :
    B.traceOf hB D = B₁.traceOf hB₁ D₁ + c⁻¹ * B₂.traceOf hB₂ D₂ := by
  -- The endomorphisms representing `D₁` and `D₂` give the diagonal blocks of the one for `D`.
  let S₁ := D₁.symmCompOfNondegenerate B₁ hB₁
  let S₂ := D₂.symmCompOfNondegenerate B₂ hB₂
  have hS₁ (v w) : B₁ (S₁ v) w = D₁ v w := D₁.symmCompOfNondegenerate_left_apply hB₁ w v
  have hS₂ (v w) : B₂ (S₂ v) w = D₂ v w := D₂.symmCompOfNondegenerate_left_apply hB₂ w v
  let S : V →ₗ[K] V := e.symm.conj (S₁.prodMap (c⁻¹ • S₂))
  have hS (v : V) : e (S v) = (S₁ (e v).1, c⁻¹ • S₂ (e v).2) := by
    simp [S, LinearEquiv.conj_apply]
  rw [B.traceOf_eq_trace hB (S := S) fun v w ↦ ?_, B₁.traceOf_eq_trace hB₁ hS₁,
    B₂.traceOf_eq_trace hB₂ hS₂,
    LinearMap.trace_eq_add_of_linearEquiv_prod e (fA := S₁) (fC := c⁻¹ • S₂) (by simp [hS])
      (by simp [hS]), map_smul, smul_eq_mul]
  rw [h, hD, hS]
  simp [hS₁, hS₂, mul_inv_cancel_left₀ hc]

end LinearMap.BilinForm
