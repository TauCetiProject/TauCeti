/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinatewise linear isometries on product Euclidean spaces

Given finite index types `I` and `J` and a scalar field `𝕜` satisfying `RCLike 𝕜`, a linear
isometry equivalence `A` of `EuclideanSpace 𝕜 I` acts on `EuclideanSpace 𝕜 (I × J)` on the first
coordinate (`EuclideanSpace.tensorLeft`), and a linear isometry equivalence `B` of
`EuclideanSpace 𝕜 J` induces a `𝕜`-linear isometry equivalence acting via conjugation on the
second coordinate (`EuclideanSpace.tensorRightConj`).

Both constructions are assembled by currying `EuclideanSpace 𝕜 (I × J)` along the appropriate
factor using `LinearIsometryEquiv.piLpCongrLeft`, `LinearIsometryEquiv.piLpCurry`, and
`LinearIsometryEquiv.piLpCongrRight`.

## Main definitions

* `EuclideanSpace.conjEquiv`: the `𝕜`-linear isometry equivalence `v ↦ conj (B (conj v))`
  associated to a linear isometry equivalence `B` of `EuclideanSpace 𝕜 J`.
* `EuclideanSpace.tensorLeft`: the linear isometry equivalence on `EuclideanSpace 𝕜 (I × J)`
  acting by `A` on the first coordinate.
* `EuclideanSpace.tensorRightConj`: the linear isometry equivalence on `EuclideanSpace 𝕜 (I × J)`
  acting by `conjEquiv B` on the second coordinate.

## Main results

* `EuclideanSpace.conjEquiv_apply`, `EuclideanSpace.tensorLeft_apply`,
  `EuclideanSpace.tensorRightConj_apply`: coordinate formulas.
* `EuclideanSpace.tensorLeft_tensorRightConj_rankOne`: action on a rank-one tensor
  `(i, j) ↦ v i * star (w j)`.
-/

public section

open scoped InnerProductSpace

namespace EuclideanSpace

variable {𝕜 : Type*} [RCLike 𝕜] {J : Type*} [Fintype J]

/-- The `𝕜`-linear isometry equivalence `v ↦ conj (B (conj v))` associated to a linear isometry
equivalence `B` of `EuclideanSpace 𝕜 J`. -/
noncomputable def conjEquiv (B : EuclideanSpace 𝕜 J ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 J) :
    EuclideanSpace 𝕜 J ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 J where
  toFun v := WithLp.toLp 2 fun j ↦ star (B (WithLp.toLp 2 fun j' ↦ star (v j')) j)
  invFun v := WithLp.toLp 2 fun j ↦ star (B.symm (WithLp.toLp 2 fun j' ↦ star (v j')) j)
  left_inv v := by
    ext j
    have h : (WithLp.toLp 2 fun j' ↦ star (star (B (WithLp.toLp 2 fun k ↦ star (v k)) j'))) =
        B (WithLp.toLp 2 fun k ↦ star (v k)) := by
      ext j'; simp
    dsimp only
    rw [h]
    simp
  right_inv v := by
    ext j
    have h : (WithLp.toLp 2 fun j' ↦ star (star (B.symm (WithLp.toLp 2 fun k ↦ star (v k)) j'))) =
        B.symm (WithLp.toLp 2 fun k ↦ star (v k)) := by
      ext j'; simp
    dsimp only
    rw [h]
    simp
  map_add' u v := by
    ext j
    have h : (WithLp.toLp 2 fun j' ↦ star ((u + v) j')) =
        (WithLp.toLp 2 fun j' ↦ star (u j')) + (WithLp.toLp 2 fun j' ↦ star (v j')) := by
      ext j'; simp
    dsimp only
    rw [h]
    simp
  map_smul' c v := by
    ext j
    have h : (WithLp.toLp 2 fun j' ↦ star ((c • v) j')) =
        star c • (WithLp.toLp 2 fun j' ↦ star (v j')) := by
      ext j'; simp
    dsimp only
    rw [h]
    simp
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have h := congrArg (· ^ 2) (B.norm_map (WithLp.toLp 2 fun j ↦ star (v j)))
    simp only [EuclideanSpace.norm_sq_eq, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      norm_star] at h ⊢
    exact h

/-- Coordinate formula for `EuclideanSpace.conjEquiv`. -/
@[simp]
theorem conjEquiv_apply (B : EuclideanSpace 𝕜 J ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 J)
    (v : EuclideanSpace 𝕜 J) (j : J) :
    conjEquiv B v j = star (B (WithLp.toLp 2 fun j' ↦ star (v j')) j) :=
  (rfl)

variable {I : Type*} [Fintype I]

/-- Linear isometry equivalence on `EuclideanSpace 𝕜 (I × J)` acting by `A` on the first
coordinate. -/
noncomputable def tensorLeft (A : EuclideanSpace 𝕜 I ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 I) :
    EuclideanSpace 𝕜 (I × J) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (I × J) :=
  let e : I × J ≃ Σ _ : J, I := (Equiv.prodComm I J).trans (Equiv.sigmaEquivProd J I).symm
  let c : EuclideanSpace 𝕜 (I × J) ≃ₗᵢ[𝕜] PiLp 2 (fun _ : J ↦ EuclideanSpace 𝕜 I) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 e).trans
      (LinearIsometryEquiv.piLpCurry 𝕜 2 fun _ : J ↦ fun _ : I ↦ 𝕜)
  c.trans ((LinearIsometryEquiv.piLpCongrRight 2 fun _ : J ↦ A).trans c.symm)

/-- Coordinate formula for `EuclideanSpace.tensorLeft`. -/
@[simp]
theorem tensorLeft_apply (A : EuclideanSpace 𝕜 I ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 I)
    (u : EuclideanSpace 𝕜 (I × J)) (x : I × J) :
    tensorLeft A u x = A (WithLp.toLp 2 fun i ↦ u (i, x.2)) x.1 := by
  simp [tensorLeft, LinearIsometryEquiv.piLpCongrLeft_apply,
    LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCurry_apply,
    LinearIsometryEquiv.piLpCurry_symm_apply, LinearIsometryEquiv.piLpCongrRight_apply,
    Sigma.uncurry, Equiv.piCongrLeft']
  rfl

/-- Linear isometry equivalence on `EuclideanSpace 𝕜 (I × J)` acting by `conjEquiv B` on the
second coordinate. -/
noncomputable def tensorRightConj (B : EuclideanSpace 𝕜 J ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 J) :
    EuclideanSpace 𝕜 (I × J) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (I × J) :=
  let e : I × J ≃ Σ _ : I, J := (Equiv.sigmaEquivProd I J).symm
  let c : EuclideanSpace 𝕜 (I × J) ≃ₗᵢ[𝕜] PiLp 2 (fun _ : I ↦ EuclideanSpace 𝕜 J) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 e).trans
      (LinearIsometryEquiv.piLpCurry 𝕜 2 fun _ : I ↦ fun _ : J ↦ 𝕜)
  c.trans ((LinearIsometryEquiv.piLpCongrRight 2 fun _ : I ↦ conjEquiv B).trans c.symm)

/-- Coordinate formula for `EuclideanSpace.tensorRightConj`. -/
@[simp]
theorem tensorRightConj_apply (B : EuclideanSpace 𝕜 J ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 J)
    (u : EuclideanSpace 𝕜 (I × J)) (x : I × J) :
    tensorRightConj B u x = star (B (WithLp.toLp 2 fun j ↦ star (u (x.1, j))) x.2) := by
  simp [tensorRightConj, LinearIsometryEquiv.piLpCongrLeft_apply,
    LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCurry_apply,
    LinearIsometryEquiv.piLpCurry_symm_apply, LinearIsometryEquiv.piLpCongrRight_apply,
    Sigma.uncurry, Sigma.curry, Equiv.piCongrLeft']

/-- Action of `tensorLeft A` followed by `tensorRightConj B` on a rank-one tensor
`(i, j) ↦ v i * star (w j)`. -/
theorem tensorLeft_tensorRightConj_rankOne
    (A : EuclideanSpace 𝕜 I ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 I)
    (B : EuclideanSpace 𝕜 J ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 J)
    (v : EuclideanSpace 𝕜 I) (w : EuclideanSpace 𝕜 J) (x : I × J) :
    tensorLeft A (tensorRightConj B (WithLp.toLp 2 fun p : I × J ↦ v p.1 * star (w p.2))) x =
      A v x.1 * star (B w x.2) := by
  have h1 : (WithLp.toLp 2 fun i ↦
      tensorRightConj B (WithLp.toLp 2 fun p : I × J ↦ v p.1 * star (w p.2)) (i, x.2)) =
      star (B w x.2) • v := by
    ext i
    have h2 : (WithLp.toLp 2 fun j ↦ star (v i * star (w j))) = star (v i) • w := by
      ext j
      simp [mul_comm]
    rw [WithLp.ofLp_toLp, tensorRightConj_apply]
    dsimp only
    rw [h2, map_smul, PiLp.smul_apply, smul_eq_mul, star_mul, star_star, PiLp.smul_apply,
      smul_eq_mul, mul_comm]
  rw [tensorLeft_apply, h1, map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]

end EuclideanSpace
