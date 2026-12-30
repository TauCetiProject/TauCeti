/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Linear isometries acting on one coordinate of a product Euclidean space

Identify `EuclideanSpace 𝕜 (I × J)` with the tensor product of `EuclideanSpace 𝕜 I` and
`EuclideanSpace 𝕜 J`. A linear isometry equivalence `A` from `EuclideanSpace 𝕜 I` to
`EuclideanSpace 𝕜 I'` then induces one from `EuclideanSpace 𝕜 (I × J)` to
`EuclideanSpace 𝕜 (I' × J)` that acts by `A` on the first coordinate. This is the coordinate form of
`LinearIsometryEquiv.rTensor`, and it is named after it.

## Main definitions

* `LinearIsometryEquiv.piLpRTensor`: the linear isometry equivalence acting by `A` on the first
  coordinate.

## Main results

* `LinearIsometryEquiv.piLpRTensor_apply`: the coordinate formula.
* `LinearIsometryEquiv.piLpRTensor_toLp_mul`: the action on a rank-one tensor
  `(i, j) ↦ v i * c j`.
-/

public section

namespace LinearIsometryEquiv

variable {𝕜 : Type*} [RCLike 𝕜] {I I' : Type*} [Fintype I] [Fintype I']

variable (𝕜 I) in
/-- A vector indexed by `I × J` as the family, indexed by `J`, of its slices. -/
private noncomputable def curryRight (J : Type*) [Fintype J] :
    EuclideanSpace 𝕜 (I × J) ≃ₗᵢ[𝕜] PiLp 2 (fun _ : J ↦ EuclideanSpace 𝕜 I) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜
    ((Equiv.prodComm I J).trans (Equiv.sigmaEquivProd J I).symm)).trans
    (LinearIsometryEquiv.piLpCurry 𝕜 2 fun _ : J ↦ fun _ : I ↦ 𝕜)

private theorem curryRight_apply {J : Type*} [Fintype J] (u : EuclideanSpace 𝕜 (I × J)) (j : J)
    (i : I) : curryRight 𝕜 I J u j i = u (i, j) := by
  simp [curryRight, LinearIsometryEquiv.piLpCongrLeft_apply, Sigma.curry, Equiv.piCongrLeft']

/-- The linear isometry equivalence from `EuclideanSpace 𝕜 (I × J)` to `EuclideanSpace 𝕜 (I' × J)`
acting by `A` on the first coordinate, the coordinate form of `LinearIsometryEquiv.rTensor`. -/
noncomputable def piLpRTensor (A : EuclideanSpace 𝕜 I ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 I') (J : Type*)
    [Fintype J] : EuclideanSpace 𝕜 (I × J) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (I' × J) :=
  ((curryRight 𝕜 I J).trans (LinearIsometryEquiv.piLpCongrRight 2 fun _ : J ↦ A)).trans
    (curryRight 𝕜 I' J).symm

/-- The coordinate formula for `LinearIsometryEquiv.piLpRTensor`. -/
@[simp]
theorem piLpRTensor_apply (A : EuclideanSpace 𝕜 I ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 I') {J : Type*}
    [Fintype J] (u : EuclideanSpace 𝕜 (I × J)) (x : I' × J) :
    A.piLpRTensor J u x = A (WithLp.toLp 2 fun i ↦ u (i, x.2)) x.1 := by
  have h : curryRight 𝕜 I J u x.2 = WithLp.toLp 2 fun i ↦ u (i, x.2) := by
    ext i
    exact curryRight_apply u x.2 i
  rw [← h, ← Prod.mk.eta (p := x), ← curryRight_apply (A.piLpRTensor J u)]
  simp [piLpRTensor]

/-- `A.piLpRTensor J` sends the rank-one tensor `v ⊗ c` to `A v ⊗ c`. -/
theorem piLpRTensor_toLp_mul (A : EuclideanSpace 𝕜 I ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 I') {J : Type*}
    [Fintype J] (v : EuclideanSpace 𝕜 I) (c : J → 𝕜) :
    A.piLpRTensor J (WithLp.toLp 2 fun x ↦ v x.1 * c x.2) =
      WithLp.toLp 2 fun x ↦ A v x.1 * c x.2 := by
  ext x
  have h : (WithLp.toLp 2 fun i ↦ v i * c x.2) = c x.2 • v := by
    ext i
    simp [mul_comm]
  rw [piLpRTensor_apply]
  simp [h, mul_comm (c x.2)]

end LinearIsometryEquiv
