/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Dual.Basic
public import TauCeti.LinearAlgebra.Dual.RightAction

/-!
# Precomposition by homogeneous scalars

A scalar shifting the source degree from `q` to `q + r` shifts the degree of a
functional from `p` to `r + p`. This works for maps to any module. The right-module
formula is the opposite-action formula applied to the double opposite scalar.
For a graded ring, right multiplication by a homogeneous element supplies the required
degree shift without a direct-sum assumption.
-/

public section

open MulOpposite

/-- Right multiplication by an element of degree `r` sends degree `q` to degree `q + r`. -/
theorem DistribSMul.isHomogeneous_toLinearMap_op (k : Type*) {A ι σ : Type*}
    [Semiring k] [Semiring A] [Module k A] [SMulCommClass Aᵐᵒᵖ k A]
    [Add ι] [SetLike σ A] (𝒜 : ι → σ) [SetLike.GradedMul 𝒜] {r : ι} {a : A} (ha : a ∈ 𝒜 r) :
    (DistribSMul.toLinearMap k A (op a)).IsHomogeneous 𝒜 𝒜 r := by
  refine LinearMap.isHomogeneous_def.mpr fun q b hb ↦ ?_
  rw [DistribSMul.toLinearMap_apply, op_smul_eq_mul]
  exact SetLike.GradedMul.mul_mem hb ha

namespace TauCeti.InternalGrading

variable {k A M V ι : Type*} [CommSemiring k] [Semiring A] [AddCommMonoid M] [Module k M]
    [AddCommMonoid V] [Module k V] [DecidableEq ι] [AddGroup ι]
    (G : InternalGrading k M ι) {r p : ι}

/-- Precomposition by a homogeneous left action adds its degree on the left. -/
theorem linearMapOpAction_mem_homPiece [Module A M] [SMulCommClass A k M] (a : Aᵐᵒᵖ)
    (ha : (DistribSMul.toLinearMap k M a.unop).IsHomogeneous G.piece G.piece r)
    {φ : M →ₗ[k] V} (hφ : φ ∈ G.homPiece V p) :
    linearMapOpAction k M V a φ ∈ G.homPiece V (r + p) := by
  have heq : linearMapOpAction k M V a φ = φ.comp (DistribSMul.toLinearMap k M a.unop) :=
    LinearMap.ext fun x ↦ by
      rw [linearMapOpAction_apply_apply, LinearMap.comp_apply, DistribSMul.toLinearMap_apply]
  rw [heq]
  exact ha.comp_mem_homPiece hφ

/-- Precomposition by a homogeneous right action adds its degree on the left. -/
theorem linearMapRightAction_mem_homPiece [Module Aᵐᵒᵖ M] [SMulCommClass Aᵐᵒᵖ k M] (a : A)
    (ha : (DistribSMul.toLinearMap k M (op a)).IsHomogeneous G.piece G.piece r)
    {φ : M →ₗ[k] V} (hφ : φ ∈ G.homPiece V p) :
    linearMapRightAction k M V a φ ∈ G.homPiece V (r + p) := by
  have h : linearMapRightAction k M V a φ = linearMapOpAction k M V (op (op a)) φ :=
    LinearMap.ext fun x ↦ by
      rw [linearMapRightAction_apply_apply, linearMapOpAction_apply_apply, unop_op]
  rw [h]
  exact G.linearMapOpAction_mem_homPiece (op (op a)) ha hφ

end TauCeti.InternalGrading
