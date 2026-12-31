/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Algebra.Module.Submodule.EqLocus

/-!
# Projections onto affine subspaces of scalar extensions

Let `W` be a subspace of a vector space `V` over a field `K`, let `v` be a vector in `V`, and let
`B` be a `K`-algebra. This file constructs a projection of the scalar extension `B ⊗[K] V` onto the
affine subspace `1 ⊗ v + W(B)`, where `W(B)` is the scalar extension of `W`. The projections for all
algebras `B` come from one complement of `W` in `V`, so they are natural in `B`.

## Main definitions

* `Submodule.sliceProjection`: the projection of `B ⊗[K] V` onto `1 ⊗ v + W(B)`.

## Main results

* `Submodule.sliceProjection_sub_mem`, `Submodule.sliceProjection_eq_self`: the projection takes
  values in `1 ⊗ v + W(B)` and fixes its points.
* `Submodule.rTensor_sliceProjection`: the projection is natural in `B`.
-/

public section

noncomputable section

open scoped TensorProduct

namespace Submodule

variable {K B B' V : Type*} [Field K] [Ring B] [Algebra K B] [Ring B'] [Algebra K B']
  [AddCommGroup V] [Module K V] (W : Submodule K V) (v : V)

/-- **The projection of the scalar extension `B ⊗[K] V` onto `1 ⊗ v + W(B)`**, for a subspace `W` of
`V`, along a chosen complement of `W` in `V`. -/
def sliceProjection (a : B ⊗[K] V) : B ⊗[K] V :=
  1 ⊗ₜ v + (W.projection _ W.exists_isCompl.choose_spec).baseChange B (a - 1 ⊗ₜ v)

/-- The defining formula of the projection onto `1 ⊗ v + W(B)`. -/
theorem sliceProjection_def (a : B ⊗[K] V) : W.sliceProjection v a =
    1 ⊗ₜ v + (W.projection _ W.exists_isCompl.choose_spec).baseChange B (a - 1 ⊗ₜ v) :=
  (rfl)

/-- The values of the projection lie in `1 ⊗ v + W(B)`. -/
theorem sliceProjection_sub_mem (a : B ⊗[K] V) :
    W.sliceProjection v a - 1 ⊗ₜ v ∈ W.baseChange B := by
  rw [sliceProjection, add_sub_cancel_left]
  induction a - 1 ⊗ₜ v using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add]; exact add_mem hu hv
  | tmul s x => exact tmul_mem_baseChange_of_mem _ (W.projection_apply_mem _ x)

variable {W v} in
/-- The projection fixes the points of `1 ⊗ v + W(B)`. -/
theorem sliceProjection_eq_self {a : B ⊗[K] V} (ha : a - 1 ⊗ₜ v ∈ W.baseChange B) :
    W.sliceProjection v a = a := by
  have h : W.baseChange B ≤ LinearMap.eqLocus
      ((W.projection _ W.exists_isCompl.choose_spec).baseChange B) LinearMap.id :=
    baseChange_le_iff_le_comap.2 fun x hx ↦ by
      simpa using congrArg _ (W.projection_apply_left _ ⟨x, hx⟩)
  rw [sliceProjection, LinearMap.mem_eqLocus.1 (h ha), LinearMap.id_apply, add_sub_cancel]

/-- The projection is idempotent. -/
@[simp]
theorem sliceProjection_sliceProjection (a : B ⊗[K] V) :
    W.sliceProjection v (W.sliceProjection v a) = W.sliceProjection v a :=
  sliceProjection_eq_self (W.sliceProjection_sub_mem v a)

/-- The projection is natural in the algebra of coefficients. -/
theorem rTensor_sliceProjection (F : B →ₐ[K] B') (a : B ⊗[K] V) :
    F.toLinearMap.rTensor V (W.sliceProjection v a) =
      W.sliceProjection v (F.toLinearMap.rTensor V a) := by
  simp [sliceProjection, LinearMap.rTensor_baseChange]

end Submodule
