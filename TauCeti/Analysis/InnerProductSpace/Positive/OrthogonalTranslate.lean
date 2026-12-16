/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# The quadratic form of a positive operator on a translate of an orthogonal complement

Let `S` be a symmetric endomorphism of an inner product space `E`, `L` a subspace and `a : E`.
The vectors `b` with `b - a ∈ Lᗮ` form a translate of `Lᗮ`. On it the condition `S b₀ ∈ L` is
sufficient for `b₀` to minimise the quadratic form `b ↦ ⟪b, S b⟫` of a positive `S`: if it holds
at `b₀`, the form at any `b` of the translate is its value at `b₀` plus `⟪b - b₀, S (b - b₀)⟫`.
Stationarity of the form at `b₀` means `S b₀ ∈ (Lᗮ)ᗮ`, so the two conditions agree when
`L = (Lᗮ)ᗮ`, for instance when `E` is finite-dimensional.

When `S` is positive and `E` is finite-dimensional, a point `b₀` satisfying the condition exists
in every translate, also when `S` is singular, and `S b₀` does not depend on the choice of `b₀`.
When moreover the kernel of `S` meets `Lᗮ` only in zero, for instance when `S` is injective, the
point itself is unique.

In statistics `S` is the covariance operator of the errors of a linear model with mean space
`L`, the translate consists of the coefficient vectors of the unbiased linear estimators of a
linear functional of the mean, and the form is their variance.

## Main results

* `LinearMap.IsSymmetric.inner_apply_self_eq_add_of_sub_mem_orthogonal`: the expansion of the
  quadratic form about a point satisfying the first-order condition.
* `LinearMap.IsPositive.exists_sub_mem_orthogonal_apply_mem`: existence of such a point.
* `LinearMap.IsPositive.apply_eq_of_sub_mem_orthogonal`,
  `LinearMap.IsPositive.existsUnique_sub_mem_orthogonal_apply_mem`: uniqueness of its image
  under `S`, and of the point when the kernel of `S` meets `Lᗮ` only in zero.
-/

public section

open scoped InnerProductSpace

namespace LinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {S : E →ₗ[𝕜] E} {L : Submodule 𝕜 E}

/-- If `S` is symmetric, `S b₀ ∈ L` and `b - b₀ ∈ Lᗮ`, then the quadratic form of `S` at `b` is
its value at `b₀` plus its value at the difference `b - b₀`. -/
theorem IsSymmetric.inner_apply_self_eq_add_of_sub_mem_orthogonal (hS : S.IsSymmetric) {b₀ b : E}
    (hb₀ : S b₀ ∈ L) (hb : b - b₀ ∈ Lᗮ) :
    ⟪b, S b⟫_𝕜 = ⟪b₀, S b₀⟫_𝕜 + ⟪b - b₀, S (b - b₀)⟫_𝕜 := by
  have h₁ : ⟪b - b₀, S b₀⟫_𝕜 = 0 := Submodule.inner_left_of_mem_orthogonal hb₀ hb
  have h₂ : ⟪b₀, S (b - b₀)⟫_𝕜 = 0 := by
    rw [← hS]
    exact Submodule.inner_right_of_mem_orthogonal hb₀ hb
  nth_rw 1 2 [← add_sub_cancel b₀ b]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, h₁, h₂, add_zero, zero_add]

/-- If `S` is positive, two vectors that differ by an element of `Lᗮ` and are both mapped into
`L` have the same image under `S`. -/
theorem IsPositive.apply_eq_of_sub_mem_orthogonal (hS : S.IsPositive) {b b' : E} (hb : S b ∈ L)
    (hb' : S b' ∈ L) (h : b - b' ∈ Lᗮ) : S b = S b' := by
  rw [← sub_eq_zero, ← map_sub]
  refine hS.apply_eq_zero_of_inner_map_self_eq_zero ?_
  rw [map_sub]
  exact Submodule.inner_right_of_mem_orthogonal (L.sub_mem hb hb') h

variable [FiniteDimensional 𝕜 E]

/-- For a positive endomorphism `S` of a finite-dimensional inner product space, a subspace `L`
and a vector `a`, some `b₀` in the translate `a + Lᗮ` satisfies `S b₀ ∈ L`. The operator `S` may
be singular. -/
theorem IsPositive.exists_sub_mem_orthogonal_apply_mem (hS : S.IsPositive) (L : Submodule 𝕜 E)
    (a : E) : ∃ b₀, b₀ - a ∈ Lᗮ ∧ S b₀ ∈ L := by
  set p : E →ₗ[𝕜] E := Lᗮ.starProjection.toLinearMap
  have hpS : p.IsSymmetric := Lᗮ.starProjection_isSymmetric
  -- With `p` the projection onto `Lᗮ`, solve `p S p x = p S a`: the right-hand side is orthogonal
  -- to the kernel of `p S p`, which is the kernel of `S p`.
  have hsymm : (p * S * p).IsSymmetric := by
    simpa only [hpS.adjoint_eq, Module.End.mul_eq_comp, comp_assoc] using
      hS.isSymmetric.conj_adjoint p
  have hmem : p (S a) ∈ (p * S * p).range := by
    rw [← hsymm.adjoint_eq, ← orthogonal_ker, hpS.ker_mul_mul_of_isPositive hS, orthogonal_ker,
      Module.End.mul_eq_comp, adjoint_comp, hS.isSymmetric.adjoint_eq, hpS.adjoint_eq]
    exact ⟨a, rfl⟩
  obtain ⟨x, hx⟩ := hmem
  refine ⟨a - p x, ?_, ?_⟩
  · rw [sub_sub_cancel_left]
    exact Lᗮ.neg_mem (Lᗮ.starProjection_apply_mem x)
  · rw [← L.orthogonal_orthogonal, ← Submodule.starProjection_apply_eq_zero_iff, map_sub, map_sub,
      sub_eq_zero]
    simpa only [p, mul_apply_eq_comp, ContinuousLinearMap.coe_coe] using hx.symm

/-- For a positive endomorphism `S` of a finite-dimensional inner product space and a subspace
`L` such that the kernel of `S` meets `Lᗮ` only in zero, for instance an injective `S`, exactly one
`b₀` in each translate `a + Lᗮ` satisfies `S b₀ ∈ L`. -/
theorem IsPositive.existsUnique_sub_mem_orthogonal_apply_mem (hS : S.IsPositive)
    {L : Submodule 𝕜 E} (hL : Disjoint Lᗮ S.ker) (a : E) :
    ∃! b₀, b₀ - a ∈ Lᗮ ∧ S b₀ ∈ L := by
  obtain ⟨b₀, h₀, h₁⟩ := hS.exists_sub_mem_orthogonal_apply_mem L a
  refine ⟨b₀, ⟨h₀, h₁⟩, fun b hb ↦ ?_⟩
  have hsub : b - b₀ ∈ Lᗮ := by simpa using Lᗮ.sub_mem hb.1 h₀
  rw [← sub_eq_zero]
  refine (Submodule.disjoint_def.1 hL) _ hsub ?_
  rw [mem_ker, map_sub, hS.apply_eq_of_sub_mem_orthogonal hb.2 h₁ hsub, sub_self]

end LinearMap
