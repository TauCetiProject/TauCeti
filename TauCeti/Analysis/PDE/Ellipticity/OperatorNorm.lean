/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic

/-!
# Elliptic operators from an operator-norm bound

An operator `M` on Euclidean space with `λ ‖ξ‖² ≤ ⟪M ξ, ξ⟫` for every `ξ` and `‖M‖ ≤ Λ` is elliptic
with constant `λ` and bounded by `Λ`, by the Cauchy–Schwarz inequality
(`TauCeti.PDE.mem_ellipticCLMSet_of_le_inner_of_norm_le`). Along the segment `(1 - t) I + t a`,
`t ∈ [0, 1]`, from the identity to an operator `a` elliptic with constant `λ`, ellipticity holds
with constant `min 1 λ` (`TauCeti.PDE.min_one_mul_norm_sq_le_inner_smul_id_add_smul_apply`).
-/

public section

open scoped InnerProductSpace

namespace TauCeti

namespace PDE

/-- An operator with `λ ‖ξ‖² ≤ ⟪M ξ, ξ⟫` for every `ξ` and operator norm at most `Λ` is elliptic
with constant `λ` and bounded by `Λ`. -/
theorem mem_ellipticCLMSet_of_le_inner_of_norm_le {ι : Type*} [Fintype ι] {lam Lam : ℝ}
    {M : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hell : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪M ξ, ξ⟫_ℝ)
    (hM : ‖M‖ ≤ Lam) : M ∈ ellipticCLMSet lam Lam :=
  mem_ellipticCLMSet_iff.2 ⟨fun ξ => by rw [real_inner_comm]; exact hell ξ,
    fun η ξ => (abs_real_inner_le_norm _ _).trans <| by
      rw [mul_assoc, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (M.le_of_opNorm_le hM ξ) (norm_nonneg η)⟩

/-- **Ellipticity along the segment from the identity.** If `a` is elliptic with constant `λ`,
`λ ‖ξ‖² ≤ ⟪a ξ, ξ⟫`, then for `t ∈ [0, 1]` the operator `(1 - t) I + t a` is elliptic with
constant `min 1 λ`. These are the principal coefficients along which the method of continuity
deforms the Laplacian into an operator with principal coefficient `a`. -/
theorem min_one_mul_norm_sq_le_inner_smul_id_add_smul_apply {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {a : V →L[ℝ] V} {lam t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪a ξ, ξ⟫_ℝ) (ξ : V) :
    min 1 lam * ‖ξ‖ ^ 2 ≤ ⟪((1 - t) • ContinuousLinearMap.id ℝ V + t • a) ξ, ξ⟫_ℝ := by
  have hm₁ : min 1 lam * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)
  have hm₂ : min 1 lam * ‖ξ‖ ^ 2 ≤ ⟪a ξ, ξ⟫_ℝ :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (h ξ)
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  nlinarith [mul_le_mul_of_nonneg_left hm₁ (sub_nonneg.2 ht.2),
    mul_le_mul_of_nonneg_left hm₂ ht.1]

end PDE

end TauCeti
