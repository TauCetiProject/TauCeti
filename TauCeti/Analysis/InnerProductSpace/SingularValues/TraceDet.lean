/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.KyFan
public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.FixedVector
import TauCeti.Analysis.InnerProductSpace.Polar.Finite

/-!
# The trace of an operator of nonpositive determinant

The trace of an endomorphism `A` of a finite-dimensional inner product space is at most the sum
`σ₀ + ⋯ + σₙ₋₁` of its singular values. If the space is real and `det A ≤ 0`, this file improves the
bound to `σ₀ + ⋯ + σₙ₋₂ - σₙ₋₁`: the smallest singular value changes its sign.

If `det A = 0`, then `σₙ₋₁ = 0` and there is nothing to prove. If `det A < 0`, write `A = U |A|`
with an orthogonal `U`. Since `det U = -1`, some `u ≠ 0` has `U u = -u`. For the reflection `R` in
the hyperplane `uᗮ`, the operator `R A` has the same singular values as `A`, so
`tr (R A) ≤ σ₀ + ⋯ + σₙ₋₁`, and `tr A` is smaller than `tr (R A)` by
`2 ⟪u, |A| u⟫ / ‖u‖² ≥ 2 σₙ₋₁`.

## Main results

* `LinearMap.trace_le_kyFanSum_sub_of_det_nonpos`: `tr A ≤ σ₀ + ⋯ + σₙ₋₁ - 2 σₙ₋₁` for
  `det A ≤ 0`. The smallest singular value `σₙ₋₁` is written `LinearMap.minimalStretch`.

## References

* J. Lawrence, J. Bernal and C. Witzgall, *A purely algebraic justification of the Kabsch–Umeyama
  algorithm*, 2019, arXiv:1902.03138v6, Proposition 1.
-/

public section

open Module
open scoped InnerProductSpace

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For an endomorphism `A` of negative determinant there is a unit vector `u` with
`⟪u, A x⟫ = -⟪u, |A| x⟫` for all `x`: a vector with `U u = -u`, where `A = U |A|`. -/
private theorem exists_unit_apply_eq_neg_operatorAbs (A : E →ₗ[ℝ] E) (hA : A.det < 0) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ x, ⟪u, A x⟫_ℝ = -⟪u, A.operatorAbs x⟫_ℝ := by
  have hinj : Function.Injective A := ker_eq_bot.1 <| by
    by_contra h
    exact hA.ne (det_eq_zero_iff_ker_ne_bot.2 h)
  obtain ⟨U, hU⟩ := A.exists_linearIsometryEquiv_eq_polarFactor hinj rfl
  have hUA : U.toLinearMap ∘ₗ A.operatorAbs = A := hU ▸ A.polarFactor_comp_operatorAbs
  -- `-U` has not the determinant `(-1) ^ n` of `-1`, so it fixes a vector.
  have hdet : (U.trans (.neg ℝ)).toLinearMap.det ≠ (-1) ^ finrank ℝ E := by
    have h₁ : (U.trans (.neg ℝ)).toLinearMap = (-1 : ℝ) • U.toLinearMap := by ext; simp
    rw [h₁, det_smul]
    intro h
    rw [mul_right_eq_self₀] at h
    have h₂ : U.toLinearMap.det = 1 := h.resolve_right (by simp)
    rw [← hUA, det_comp, h₂, one_mul] at hA
    exact hA.not_ge A.isPositive_operatorAbs.det_nonneg
  obtain ⟨v, hv₀, hv⟩ := LinearIsometryEquiv.exists_ne_zero_apply_eq_self_of_det_ne hdet
  have hv' : U v = -v := by simpa [neg_eq_iff_eq_neg] using hv
  refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hv₀, fun x ↦ ?_⟩
  have h : ⟪v, A x⟫_ℝ = -⟪v, A.operatorAbs x⟫_ℝ := by
    rw [← U.inner_map_map v (A.operatorAbs x), hv', inner_neg_left, neg_neg]
    exact congr(⟪v, $hUA x⟫_ℝ).symm
  simp only [real_inner_smul_left, h, mul_neg]

/-- **The trace of an operator of nonpositive determinant.** For an endomorphism `A` of an
`n`-dimensional real inner product space with `det A ≤ 0`, the trace is at most
`σ₀(A) + ⋯ + σₙ₋₂(A) - σₙ₋₁(A)`. Without a condition on the determinant the bound is
`σ₀(A) + ⋯ + σₙ₋₁(A)`, by `LinearMap.norm_trace_comp_linearIsometryEquiv_le_kyFanSum`. -/
theorem trace_le_kyFanSum_sub_of_det_nonpos (A : E →ₗ[ℝ] E) (hA : A.det ≤ 0) :
    trace ℝ E A ≤ A.kyFanSum (finrank ℝ E) - 2 * A.minimalStretch := by
  obtain hA | hA := hA.eq_or_lt
  · have hinj : ¬ Function.Injective A := fun h ↦
      det_eq_zero_iff_ker_ne_bot.1 hA (ker_eq_bot.2 h)
    rw [A.minimalStretch_eq_zero_of_not_injective hinj, mul_zero, sub_zero]
    refine (Real.le_norm_self _).trans ?_
    simpa using! A.norm_trace_comp_linearIsometryEquiv_le_kyFanSum (.refl ℝ _)
  obtain ⟨u, hu, hAu⟩ := A.exists_unit_apply_eq_neg_operatorAbs hA
  let R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ u)ᗮ.reflection
  have hRA : R.toLinearMap ∘ₗ A = A - (2 : ℝ) • (innerₛₗ ℝ (adjoint A u)).smulRight u := by
    ext x
    simp [R, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hu,
      adjoint_inner_left]
    module
  have htr : trace ℝ E (R.toLinearMap ∘ₗ A) = trace ℝ E A + 2 * ⟪u, A.operatorAbs u⟫_ℝ := by
    rw [hRA, map_sub, map_smul, trace_smulRight]
    simp [adjoint_inner_left, hAu]
  have hle : trace ℝ E (R.toLinearMap ∘ₗ A) ≤ A.kyFanSum (finrank ℝ E) := by
    rw [trace_comp_comm']
    exact (Real.le_norm_self _).trans (A.norm_trace_comp_linearIsometryEquiv_le_kyFanSum R)
  have hmin : A.minimalStretch ≤ ⟪u, A.operatorAbs u⟫_ℝ := by
    have h := LinearMap.le_re_inner_of_eigenbasis A.operatorAbs A.rightSingularBasis
      A.operatorAbs_rightSingularBasis (s := Set.univ)
      (fun i _ ↦ A.minimalStretch_le_singularValues i.isLt) (x := u) (by simp)
    simpa [hu, real_inner_comm] using h
  linarith

end LinearMap
