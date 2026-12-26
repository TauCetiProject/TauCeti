/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Lie.Tangent.Differential
import TauCeti.Geometry.Manifold.ModelWithCorners.LinearEquiv

/-!
# Lie groups under a linear change of model coordinates

A Lie group modelled on `E` through `I` is also a Lie group through the model
`I.transContinuousLinearEquiv e`, for a continuous linear equivalence `e : E ≃L[𝕜] F`
(`TauCeti.Lie.instLieGroupTransContinuousLinearEquiv`). The differentials of an endomorphism of
the group in the two models are conjugate, so they have the same determinant
(`MonoidHom.det_groupLieAlgebraMap_transContinuousLinearEquiv`). This allows a norm on the model
space to be replaced by an equivalent one.
-/

public section

open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- A Lie group remains a Lie group after a continuous linear change of model coordinates. -/
instance TauCeti.Lie.instLieGroupTransContinuousLinearEquiv {n : ℕ∞ω} [LieGroup I n G]
    (e : E ≃L[𝕜] F) : LieGroup (I.transContinuousLinearEquiv e) n G where
  contMDiff_mul := by
    have hid : ContMDiff (I.transContinuousLinearEquiv e) I n (id : G → G) :=
      e.contMDiff_transContinuousLinearEquiv_left.2 contMDiff_id
    exact e.contMDiff_transContinuousLinearEquiv_right.2
      ((contMDiff_mul I n).comp (hid.prodMap hid))
  contMDiff_inv := e.contMDiff_transContinuousLinearEquiv_right.2
    (e.contMDiff_transContinuousLinearEquiv_left.2 (contMDiff_inv I n))

/-- The determinant of the differential of an endomorphism of a Lie group does not change under a
continuous linear change of model coordinates. -/
@[simp]
theorem MonoidHom.det_groupLieAlgebraMap_transContinuousLinearEquiv (φ : G →* G) (e : E ≃L[𝕜] F) :
    LinearMap.det (φ.groupLieAlgebraMap (I.transContinuousLinearEquiv e)
        (I.transContinuousLinearEquiv e) :
      GroupLieAlgebra (I.transContinuousLinearEquiv e) G →ₗ[𝕜]
        GroupLieAlgebra (I.transContinuousLinearEquiv e) G) =
      LinearMap.det (φ.groupLieAlgebraMap I I : GroupLieAlgebra I G →ₗ[𝕜] GroupLieAlgebra I G) := by
  -- Lie algebras in the two models are the model spaces `E` and `F` by definition
  let e' : GroupLieAlgebra I G ≃ₗ[𝕜] GroupLieAlgebra (I.transContinuousLinearEquiv e) G :=
    e.toLinearEquiv
  rw [← LinearMap.det_conj (φ.groupLieAlgebraMap I I :
    GroupLieAlgebra I G →ₗ[𝕜] GroupLieAlgebra I G) e']
  congr 1
  ext v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ContinuousLinearMap.coe_coe,
    groupLieAlgebraMap_apply, I.mfderiv_transContinuousLinearEquiv I e e φ 1]
  rfl
