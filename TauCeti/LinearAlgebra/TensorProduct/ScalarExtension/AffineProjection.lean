/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule

/-!
# Projections onto affine subspaces of scalar extensions

Let `V` be a module over a commutative ring `K` and let `W` be a submodule of `V` with a complement
`U`. Let `v` be a vector in `V`, and let `B` be a `K`-algebra. This file constructs the projection
of the scalar extension `B ⊗[K] V` onto the affine subspace `1 ⊗ v + W(B)` along `U(B)`, where
`W(B)` and `U(B)` are the scalar extensions of `W` and `U`. It is natural in `B`.

## Main definitions

* `Submodule.affineProjection`: the projection of `B ⊗[K] V` onto `1 ⊗ v + W(B)` along `U(B)`.

## Main results

* `Submodule.affineProjection_sub_mem`, `Submodule.sub_affineProjection_mem`: the projection takes
  values in `1 ⊗ v + W(B)`, and changes an element by an element of `U(B)`.
* `Submodule.affineProjection_eq_iff`: these two properties determine the projection.
* `Submodule.affineProjection_eq_self_iff`: its fixed points are the points of `1 ⊗ v + W(B)`.
* `Submodule.rTensor_affineProjection`: the projection is natural in `B`.
-/

public section

noncomputable section

open scoped TensorProduct

namespace Submodule

variable {K B B' V : Type*} [CommRing K] [Ring B] [Algebra K B] [Ring B'] [Algebra K B']
  [AddCommGroup V] [Module K V] (W U : Submodule K V) (h : IsCompl W U) (v : V)

/-- **The projection of the scalar extension `B ⊗[K] V` onto `1 ⊗ v + W(B)` along `U(B)`**, for a
submodule `W` of `V` with complement `U`. -/
def affineProjection (a : B ⊗[K] V) : B ⊗[K] V :=
  1 ⊗ₜ v + (W.projection U h).baseChange B (a - 1 ⊗ₜ v)

/-- The defining formula of the projection onto `1 ⊗ v + W(B)`. -/
theorem affineProjection_def (a : B ⊗[K] V) : W.affineProjection U h v a =
    1 ⊗ₜ v + (W.projection U h).baseChange B (a - 1 ⊗ₜ v) :=
  (rfl)

/-- The values of the projection lie in `1 ⊗ v + W(B)`. -/
@[simp]
theorem affineProjection_sub_mem (a : B ⊗[K] V) :
    W.affineProjection U h v a - 1 ⊗ₜ v ∈ W.baseChange B := by
  rw [affineProjection, add_sub_cancel_left]
  exact baseChange_apply_mem_baseChange (P := ⊤) (fun x _ ↦ W.projection_apply_mem h x) (by simp)

/-- The projection changes an element by an element of `U(B)`. -/
@[simp]
theorem sub_affineProjection_mem (a : B ⊗[K] V) :
    a - W.affineProjection U h v a ∈ U.baseChange B := by
  have hU : a - W.affineProjection U h v a =
      (U.projection W h.symm).baseChange B (a - 1 ⊗ₜ v) := by
    rw [affineProjection, projection_eq_id_sub_projection h, LinearMap.baseChange_sub,
      LinearMap.baseChange_id, LinearMap.sub_apply, LinearMap.id_apply, sub_sub]
  rw [hU]
  exact baseChange_apply_mem_baseChange (P := ⊤) (fun x _ ↦ U.projection_apply_mem _ x) (by simp)

variable {W U h v}

/-- **The characterization of the projection**: the value at `a` is the only point `b` of
`1 ⊗ v + W(B)` for which `a - b` lies in `U(B)`. -/
theorem affineProjection_eq_iff {a b : B ⊗[K] V} : W.affineProjection U h v a = b ↔
    b - 1 ⊗ₜ v ∈ W.baseChange B ∧ a - b ∈ U.baseChange B := by
  refine ⟨fun hb ↦ hb ▸ ⟨W.affineProjection_sub_mem U h v a, W.sub_affineProjection_mem U h v a⟩,
    fun ⟨hW, hU⟩ ↦ ?_⟩
  rw [affineProjection, ← sub_add_sub_cancel a b, map_add,
    baseChange_apply_eq_smul (0 : K) (fun x hx ↦ by simpa using hx) hU,
    baseChange_apply_eq_smul (1 : K) (fun x hx ↦ by simpa using hx) hW, map_zero, zero_smul,
    zero_add, map_one, one_smul, add_sub_cancel]

/-- The projection is constant on the cosets of `U(B)`. -/
theorem affineProjection_add_of_mem {u : B ⊗[K] V} (hu : u ∈ U.baseChange B) (a : B ⊗[K] V) :
    W.affineProjection U h v (a + u) = W.affineProjection U h v a :=
  affineProjection_eq_iff.2 ⟨W.affineProjection_sub_mem U h v a, by
    rw [add_sub_right_comm]
    exact add_mem (W.sub_affineProjection_mem U h v a) hu⟩

/-- The projection fixes the points of `1 ⊗ v + W(B)`. -/
theorem affineProjection_eq_self {a : B ⊗[K] V} (ha : a - 1 ⊗ₜ v ∈ W.baseChange B) :
    W.affineProjection U h v a = a :=
  affineProjection_eq_iff.2 ⟨ha, by simp⟩

variable (W U h v)

/-- The fixed points of the projection are the points of `1 ⊗ v + W(B)`. -/
@[simp]
theorem affineProjection_eq_self_iff {a : B ⊗[K] V} :
    W.affineProjection U h v a = a ↔ a - 1 ⊗ₜ v ∈ W.baseChange B :=
  ⟨fun ha ↦ ha ▸ W.affineProjection_sub_mem U h v a, affineProjection_eq_self⟩

/-- The projection is idempotent. -/
@[simp]
theorem affineProjection_affineProjection (a : B ⊗[K] V) :
    W.affineProjection U h v (W.affineProjection U h v a) = W.affineProjection U h v a :=
  affineProjection_eq_self (W.affineProjection_sub_mem U h v a)

/-- The projection is natural in the algebra of coefficients. Only linearity of `F` and `F 1 = 1`
are used, so `F` can be the linear map underlying a homomorphism of algebras. -/
@[simp]
theorem rTensor_affineProjection {F : B →ₗ[K] B'} (hF : F 1 = 1) (a : B ⊗[K] V) :
    F.rTensor V (W.affineProjection U h v a) = W.affineProjection U h v (F.rTensor V a) := by
  have hP (P : V →ₗ[K] V) (x : B ⊗[K] V) :
      F.rTensor V (P.baseChange B x) = P.baseChange B' (F.rTensor V x) := by
    simp only [LinearMap.baseChange_eq_lTensor, ← LinearMap.comp_apply,
      LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  simp [affineProjection, hP, hF]

end Submodule
