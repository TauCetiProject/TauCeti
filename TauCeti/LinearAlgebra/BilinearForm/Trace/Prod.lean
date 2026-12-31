/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Trace.Basic
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# The trace with respect to a warped sum of bilinear forms

On `A × C`, identified with `V` by a linear equivalence, let `B` be the orthogonal sum
`B₁ + c B₂` of nondegenerate forms. The trace with respect to `B` of a bilinear map `D` with
diagonal blocks `D₁` on `A` and `D₂` on `C` is `tr_{B₁} D₁ + c⁻¹ tr_{B₂} D₂`; the mixed blocks of
`D` do not contribute. This is the algebra behind the scalar curvature of products and warped
products, where `c` is the square of the warping function.

## Main results

* `LinearMap.BilinForm.traceOf_eq_add_of_linearEquiv_prod`: the trace formula.
-/

public section

open Module

namespace LinearMap.BilinForm

/-- Let the linear equivalence `e : V ≃ A × C` carry `B` to the orthogonal sum `B₁ + c B₂`, where
`B`, `B₁` and `B₂` are nondegenerate, and let `D₁` and `D₂` be the diagonal blocks of the bilinear
map `D` on `V`. Then `tr_B D = tr_{B₁} D₁ + c⁻¹ tr_{B₂} D₂`, whatever the mixed blocks of `D` are.
If `c = 0`, then `C` is trivial and the last term is `0`. -/
theorem traceOf_eq_add_of_linearEquiv_prod {K V A C W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] A × C) {B : LinearMap.BilinForm K V} {B₁ : LinearMap.BilinForm K A}
    {B₂ : LinearMap.BilinForm K C} {c : K} {D : LinearMap.BilinMap K V W}
    {D₁ : LinearMap.BilinMap K A W} {D₂ : LinearMap.BilinMap K C W}
    (hB : B.Nondegenerate) (hB₁ : B₁.Nondegenerate) (hB₂ : B₂.Nondegenerate)
    (h : ∀ v w, B v w = B₁ (e v).1 (e w).1 + c * B₂ (e v).2 (e w).2)
    (hD₁ : ∀ a a', D (e.symm (a, 0)) (e.symm (a', 0)) = D₁ a a')
    (hD₂ : ∀ x x', D (e.symm (0, x)) (e.symm (0, x')) = D₂ x x') :
    B.traceOf hB D = B₁.traceOf hB₁ D₁ + c⁻¹ • B₂.traceOf hB₂ D₂ := by
  let b₁ := finBasis K A
  let b₂ := finBasis K C
  -- For `c = 0` the factor `C` lies in the kernel of `B`, so its basis is empty.
  have hc (j : Fin (finrank K C)) : c ≠ 0 := fun hc ↦ b₂.ne_zero j <| by
    simpa using hB.1 (e.symm (0, b₂ j)) fun w ↦ by simp [h, hc]
  have hdual : ⇑(B.dualBasis hB ((b₁.prod b₂).map e.symm)) =
      Sum.elim (fun i ↦ e.symm (B₁.dualBasis hB₁ b₁ i, 0))
        fun j ↦ c⁻¹ • e.symm (0, B₂.dualBasis hB₂ b₂ j) := by
    refine (B.dualBasis_eq_iff hB _ _).mpr ?_
    rintro (i | i) (j | j)
    · simp [h, apply_dualBasis_left]
    · simp [h]
    · simp [h]
    · simp [h, apply_dualBasis_left, hc i]
  rw [B.traceOf_eq_sum_dualBasis hB D ((b₁.prod b₂).map e.symm), hdual,
    B₁.traceOf_eq_sum_dualBasis hB₁ D₁ b₁, B₂.traceOf_eq_sum_dualBasis hB₂ D₂ b₂,
    Fintype.sum_sum_type, Finset.smul_sum]
  simp [hD₁, hD₂]

end LinearMap.BilinForm
