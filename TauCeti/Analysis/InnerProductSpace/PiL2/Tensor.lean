/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.Conjugation

/-!
# Coordinatewise linear isometries on product Euclidean spaces

Given finite index types `I` and `J` and a scalar field `𝕜` satisfying `RCLike 𝕜`, a linear
isometry equivalence `A` of `EuclideanSpace 𝕜 I` acts on `EuclideanSpace 𝕜 (I × J)` on the first
coordinate (`LinearIsometryEquiv.tensorLeft`), and a linear isometry equivalence `B` of
`EuclideanSpace 𝕜 J` induces a `𝕜`-linear isometry equivalence acting via conjugation on the
second coordinate (`LinearIsometryEquiv.tensorRightConj`).

Both constructions are assembled by currying `EuclideanSpace 𝕜 (I × J)` along the appropriate
factor using `LinearIsometryEquiv.piLpCongrLeft`, `LinearIsometryEquiv.piLpCurry`, and
`LinearIsometryEquiv.piLpCongrRight`.

## Main definitions

* `LinearIsometryEquiv.conjEquiv`: the `𝕜`-linear isometry equivalence `v ↦ conj (B (conj v))`
  associated to a linear isometry equivalence `B` of `EuclideanSpace 𝕜 J`.
* `LinearIsometryEquiv.tensorLeft`: the linear isometry equivalence on `EuclideanSpace 𝕜 (I × J)`
  acting by `A` on the first coordinate.
* `LinearIsometryEquiv.tensorRightConj`: the linear isometry equivalence on
  `EuclideanSpace 𝕜 (I × J)` acting by `conjEquiv B` on the second coordinate.

## Main results

* `LinearIsometryEquiv.conjEquiv_apply`, `LinearIsometryEquiv.tensorLeft_apply`,
  `LinearIsometryEquiv.tensorRightConj_apply`: coordinate formulas.
* `LinearIsometryEquiv.tensorLeft_tensorRightConj_rankOne`: action on a rank-one tensor
  `(i, j) ↦ v i * star (w j)`.
-/

public section

open scoped InnerProductSpace

namespace LinearIsometryEquiv

variable {𝕜 : Type*} [RCLike 𝕜] {J : Type*} [Fintype J]

/-- The `𝕜`-linear isometry equivalence `v ↦ conj (B (conj v))` associated to a linear isometry
equivalence `B` of `EuclideanSpace 𝕜 J`. -/
noncomputable def conjEquiv (B : EuclideanSpace 𝕜 J ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 J) :
    EuclideanSpace 𝕜 J ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 J :=
  let C := (EuclideanSpace.basisFun J 𝕜).conjugation
  (C.trans B).trans C

/-- Coordinate formula for `LinearIsometryEquiv.conjEquiv`. -/
@[simp]
theorem conjEquiv_apply (B : EuclideanSpace 𝕜 J ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 J)
    (v : EuclideanSpace 𝕜 J) (j : J) :
    B.conjEquiv v j = star (B (WithLp.toLp 2 fun j' ↦ star (v j')) j) := by
  have h : (EuclideanSpace.basisFun J 𝕜).conjugation v = WithLp.toLp 2 fun j' ↦ star (v j') := by
    ext j'
    exact EuclideanSpace.basisFun_conjugation_apply v j'
  simp [conjEquiv, h]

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

/-- Coordinate formula for `LinearIsometryEquiv.tensorLeft`. -/
@[simp]
theorem tensorLeft_apply (A : EuclideanSpace 𝕜 I ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 I)
    (u : EuclideanSpace 𝕜 (I × J)) (x : I × J) :
    A.tensorLeft u x = A (WithLp.toLp 2 fun i ↦ u (i, x.2)) x.1 := by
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
  c.trans ((LinearIsometryEquiv.piLpCongrRight 2 fun _ : I ↦ B.conjEquiv).trans c.symm)

/-- Coordinate formula for `LinearIsometryEquiv.tensorRightConj`. -/
@[simp]
theorem tensorRightConj_apply (B : EuclideanSpace 𝕜 J ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 J)
    (u : EuclideanSpace 𝕜 (I × J)) (x : I × J) :
    B.tensorRightConj u x = star (B (WithLp.toLp 2 fun j ↦ star (u (x.1, j))) x.2) := by
  simp [tensorRightConj, LinearIsometryEquiv.piLpCongrLeft_apply,
    LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCurry_apply,
    LinearIsometryEquiv.piLpCurry_symm_apply, LinearIsometryEquiv.piLpCongrRight_apply,
    Sigma.uncurry, Sigma.curry, Equiv.piCongrLeft']

/-- Action of `tensorRightConj B` followed by `tensorLeft A` on a rank-one tensor
`(i, j) ↦ v i * star (w j)`. -/
theorem tensorLeft_tensorRightConj_rankOne
    (A : EuclideanSpace 𝕜 I ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 I)
    (B : EuclideanSpace 𝕜 J ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 J)
    (v : EuclideanSpace 𝕜 I) (w : EuclideanSpace 𝕜 J) (x : I × J) :
    A.tensorLeft (B.tensorRightConj (WithLp.toLp 2 fun p : I × J ↦ v p.1 * star (w p.2))) x =
      A v x.1 * star (B w x.2) := by
  have h1 : (WithLp.toLp 2 fun i ↦
      B.tensorRightConj (WithLp.toLp 2 fun p : I × J ↦ v p.1 * star (w p.2)) (i, x.2)) =
      star (B w x.2) • v := by
    ext i
    have h2 : (WithLp.toLp 2 fun j ↦ star (v i * star (w j))) = star (v i) • w := by
      ext j
      simp [mul_comm]
    rw [WithLp.ofLp_toLp, tensorRightConj_apply]
    dsimp only
    rw [h2]
    simp [mul_comm]
  rw [tensorLeft_apply, h1]
  simp [mul_comm]

end LinearIsometryEquiv
