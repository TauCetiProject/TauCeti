/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule

/-!
# Projections onto affine subspaces of scalar extensions

Let `W` be a subspace of a vector space `V` over a field `K`, let `v` be a vector in `V`, and let
`B` be a `K`-algebra. This file constructs a projection of the scalar extension `B ⊗[K] V` onto the
affine subspace `1 ⊗ v + W(B)`, where `W(B)` is the scalar extension of `W`. The projections for all
algebras `B` come from one complement of `W` in `V`, so they are natural in `B`.

## Main definitions

* `Submodule.affineProjection`: the projection of `B ⊗[K] V` onto `1 ⊗ v + W(B)`.

## Main results

* `Submodule.affineProjection_sub_mem`, `Submodule.affineProjection_eq_self_iff`: the projection
  takes values in `1 ⊗ v + W(B)`, and its fixed points are the points of this subspace.
* `Submodule.rTensor_affineProjection`: the projection is natural in `B`.
-/

public section

noncomputable section

open scoped TensorProduct

namespace Submodule

variable {K B B' V : Type*} [Field K] [Ring B] [Algebra K B] [Ring B'] [Algebra K B']
  [AddCommGroup V] [Module K V] (W : Submodule K V) (v : V)

/-- **The projection of the scalar extension `B ⊗[K] V` onto `1 ⊗ v + W(B)`**, for a subspace `W` of
`V`, along a chosen complement of `W` in `V`. -/
def affineProjection (a : B ⊗[K] V) : B ⊗[K] V :=
  1 ⊗ₜ v + (W.projection _ W.exists_isCompl.choose_spec).baseChange B (a - 1 ⊗ₜ v)

/-- The defining formula of the projection onto `1 ⊗ v + W(B)`. -/
theorem affineProjection_def (a : B ⊗[K] V) : W.affineProjection v a =
    1 ⊗ₜ v + (W.projection _ W.exists_isCompl.choose_spec).baseChange B (a - 1 ⊗ₜ v) :=
  (rfl)

/-- The values of the projection lie in `1 ⊗ v + W(B)`. -/
@[simp]
theorem affineProjection_sub_mem (a : B ⊗[K] V) :
    W.affineProjection v a - 1 ⊗ₜ v ∈ W.baseChange B := by
  rw [affineProjection, add_sub_cancel_left]
  exact baseChange_apply_mem_baseChange (P := ⊤) (fun x _ ↦ W.projection_apply_mem _ x) (by simp)

variable {W v} in
/-- The projection fixes the points of `1 ⊗ v + W(B)`. -/
theorem affineProjection_eq_self {a : B ⊗[K] V} (ha : a - 1 ⊗ₜ v ∈ W.baseChange B) :
    W.affineProjection v a = a := by
  rw [affineProjection, baseChange_apply_eq_smul (1 : K) (fun x hx ↦ by simpa using hx) ha, map_one,
    one_smul, add_sub_cancel]

/-- The fixed points of the projection are the points of `1 ⊗ v + W(B)`. -/
@[simp]
theorem affineProjection_eq_self_iff {a : B ⊗[K] V} :
    W.affineProjection v a = a ↔ a - 1 ⊗ₜ v ∈ W.baseChange B :=
  ⟨fun h ↦ h ▸ W.affineProjection_sub_mem v a, affineProjection_eq_self⟩

/-- The projection is idempotent. -/
@[simp]
theorem affineProjection_affineProjection (a : B ⊗[K] V) :
    W.affineProjection v (W.affineProjection v a) = W.affineProjection v a :=
  affineProjection_eq_self (W.affineProjection_sub_mem v a)

/-- The projection is natural in the algebra of coefficients. -/
@[simp]
theorem rTensor_affineProjection (F : B →ₐ[K] B') (a : B ⊗[K] V) :
    F.toLinearMap.rTensor V (W.affineProjection v a) =
      W.affineProjection v (F.toLinearMap.rTensor V a) := by
  simp [affineProjection, LinearMap.rTensor_baseChange]

end Submodule
