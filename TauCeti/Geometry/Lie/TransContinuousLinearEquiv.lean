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
(`TauCeti.Lie.instLieGroupTransContinuousLinearEquiv`). The differentials of a homomorphism in the
old and new models are conjugate (`MonoidHom.groupLieAlgebraMap_transContinuousLinearEquiv_apply`),
so those of an endomorphism have the same determinant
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

/-- **Differentials of homomorphisms under a linear change of model coordinates.** If the models of
`K` and `G` are changed by `e'` and `e`, then the differential at the identity of `φ : K →* G` is
conjugated by them: the new differential sends `e' v` to the image under `e` of the old differential
of `v`. Tangent vectors are read in the model spaces through `tangentSpaceCastModel`. -/
theorem MonoidHom.groupLieAlgebraMap_transContinuousLinearEquiv_apply
    {E' F' H' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F']
    [NormedSpace 𝕜 F'] [TopologicalSpace H'] (J : ModelWithCorners 𝕜 E' H')
    {K : Type*} [TopologicalSpace K] [ChartedSpace H' K] [Group K]
    (φ : K →* G) (e' : E' ≃L[𝕜] F') (e : E ≃L[𝕜] F) (v : GroupLieAlgebra J K) :
    φ.groupLieAlgebraMap (J.transContinuousLinearEquiv e') (I.transContinuousLinearEquiv e)
        ((tangentSpaceCastModel (J.transContinuousLinearEquiv e') (1 : K)).symm
          (e' (tangentSpaceCastModel J (1 : K) v))) =
      (tangentSpaceCastModel (I.transContinuousLinearEquiv e) (1 : G)).symm
        (e (tangentSpaceCastModel I (1 : G) (φ.groupLieAlgebraMap J I v))) := by
  rw [groupLieAlgebraMap_apply, groupLieAlgebraMap_apply,
    J.mfderiv_transContinuousLinearEquiv I e' e]
  -- the casts between tangent spaces and model spaces are the identity by definition
  exact congrArg (fun w : E' ↦ e ((mfderiv J I φ 1 : E' →L[𝕜] E) w)) (e'.symm_apply_apply v)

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
  obtain ⟨w, rfl⟩ := e'.surjective v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ContinuousLinearMap.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact φ.groupLieAlgebraMap_transContinuousLinearEquiv_apply I I e e w
