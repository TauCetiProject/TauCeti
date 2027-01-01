/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.Smoothness
public import TauCeti.Geometry.Lie.RestrictScalars
public import TauCeti.Geometry.Manifold.Algebra.Monoid
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Holomorphic homomorphisms and the exponential

Let `G` and `G'` be complex Lie groups modelled on finite-dimensional complex spaces `E` and `E'`.
A holomorphic homomorphism `γ : G → G'` satisfies `γ (exp v) = exp (dγ v)`, where `exp` is the
exponential of the underlying real Lie group and `dγ : E → E'` is the complex derivative of `γ` at
the identity. This is the naturality of the exponential for real Lie groups
(`MonoidHom.map_mulInvariantExp`), with the real derivative read as the complex one. The groups
need not be commutative or connected.

## Main results

* `ContMDiffMonoidMorphism.map_mulInvariantExp_complex`: a holomorphic homomorphism intertwines the
  exponentials through its complex derivative at the identity.
* `ContMDiffMonoidMorphism.eq_mfderiv_of_map_mulInvariantExp`: the derivative is the only
  `ℂ`-linear map with this property.

## References

* J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer Monographs in
  Mathematics (2012), §15.1, for complex Lie groups as real Lie groups.
-/

public section

open TauCeti

open scoped ContDiff Manifold

namespace ContMDiffMonoidMorphism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
  [T2Space G] [LieGroup 𝓘(ℂ, E) ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedSpace ℝ E']
  [IsScalarTower ℝ ℂ E'] [FiniteDimensional ℝ E']
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace E' G'] [Group G']
  [T2Space G'] [LieGroup 𝓘(ℂ, E') ∞ G']

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The underlying real Lie group; a local instance for this file. -/
local instance {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [TopologicalSpace K] [ChartedSpace F K] [Group K]
    [LieGroup 𝓘(ℂ, F) ∞ K] : LieGroup 𝓘(ℝ, F) ∞ K :=
  LieGroup.restrictScalars_self ℝ (𝕜 := ℂ)

/-- **A holomorphic homomorphism intertwines the exponentials through its complex derivative at the
identity**: `γ (exp v) = exp (dγ v)`. -/
theorem map_mulInvariantExp_complex (γ : ContMDiffMonoidMorphism 𝓘(ℂ, E) 𝓘(ℂ, E') ω G G') (v : E) :
    γ (mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) (v : GroupLieAlgebra 𝓘(ℝ, E) G)) =
      mulInvariantExp (I := 𝓘(ℝ, E')) (G := G')
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') γ 1 v : GroupLieAlgebra 𝓘(ℝ, E') G') := by
  have hγ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ γ.toMonoidHom := by
    have h := (γ.contMDiff_toFun.of_le le_top : ContMDiff _ _ ∞ _).restrictScalars ℝ
    rwa [modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars] at h
  -- The real derivative of `γ` at the identity is its complex derivative.
  exact (γ.toMonoidHom.map_mulInvariantExp hγ v).trans <|
    congrArg (mulInvariantExp (I := 𝓘(ℝ, E')) (G := G')) <|
      (γ.toMonoidHom.groupLieAlgebraMap_apply 𝓘(ℝ, E) v).trans <|
        ((γ.contMDiff_toFun 1).mdifferentiableAt
          (by simp)).mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v

/-- The derivative at the identity of a holomorphic homomorphism `γ` is the only `ℂ`-linear map `F`
with `exp (F v) = γ (exp v)`. -/
theorem eq_mfderiv_of_map_mulInvariantExp (γ : ContMDiffMonoidMorphism 𝓘(ℂ, E) 𝓘(ℂ, E') ω G G')
    {F : E →ₗ[ℂ] E'}
    (hF : ∀ v : E, mulInvariantExp (I := 𝓘(ℝ, E')) (G := G') (F v : GroupLieAlgebra 𝓘(ℝ, E') G') =
      γ (mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) (v : GroupLieAlgebra 𝓘(ℝ, E) G))) (v : E) :
    F v = mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') γ 1 v := by
  have : FiniteDimensional ℂ E := .of_restrictScalars_finite ℝ ℂ E
  -- A linear map `L` is the derivative at `0` of `exp ∘ L`, read in the chart at the identity.
  have key (L : E →L[ℂ] E') : HasFDerivAt (fun w : E ↦ extChartAt 𝓘(ℂ, E') (1 : G')
      (mulInvariantExp (I := 𝓘(ℝ, E')) (L w : GroupLieAlgebra 𝓘(ℝ, E') G'))) L 0 := by
    have h := hasFDerivAt_extChartAt_mulInvariantExp_zero_complex (E := E') (G := G')
    rw [← map_zero L] at h
    exact (h.comp 0 L.hasFDerivAt).congr_fderiv (ContinuousLinearMap.id_comp L)
  -- The tangent spaces at the identity are by definition the model spaces.
  let D : E →L[ℂ] E' := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') γ 1
  exact DFunLike.congr_fun ((key F.toContinuousLinearMap).unique <|
    (key D).congr_of_eventuallyEq <| .of_forall fun w ↦ congrArg (extChartAt 𝓘(ℂ, E') (1 : G'))
      ((hF w).trans (γ.map_mulInvariantExp_complex w))) v

end ContMDiffMonoidMorphism
