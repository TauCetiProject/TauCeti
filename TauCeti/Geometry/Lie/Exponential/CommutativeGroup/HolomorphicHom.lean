/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.ComplexTorus
public import TauCeti.Geometry.Manifold.Algebra.Monoid
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Holomorphic homomorphisms of commutative complex Lie groups

Let `G` and `G'` be complex Lie groups modelled on finite-dimensional complex spaces `E` and `E'`.
A holomorphic homomorphism `γ : G → G'` satisfies `γ (exp v) = exp (dγ v)`, where `exp` is the
exponential of the underlying real Lie group and `dγ : E → E'` is the complex derivative of `γ` at
the identity.

If `G` and `G'` are commutative, `dγ` therefore takes the kernel of `exp : E → G` into the kernel of
`exp : E' → G'`. When `G` is moreover preconnected, every `ℂ`-linear map with this property is the
derivative of a unique holomorphic homomorphism, so that holomorphic homomorphisms `G → G'` are
exactly the `ℂ`-linear maps `E → E'` preserving the kernels
(`ContMDiffMonoidMorphism.mfderivKerEquiv`). For complex tori these are the linear maps taking the
first lattice into the second. This is the complex analogue of
`ContinuousMonoidHom.lieMapKerEquiv`, which treats continuous homomorphisms and real-linear maps.

## Main definitions

* `ContMDiffMonoidMorphism.mfderivKerEquiv`: holomorphic homomorphisms `G → G'` are the `ℂ`-linear
  maps `E → E'` that take the kernel of the exponential into the kernel of the exponential.

## Main results

* `ContMDiffMonoidMorphism.map_mulInvariantExp_complex`: a holomorphic homomorphism intertwines the
  exponentials through its complex derivative at the identity.
* `ContMDiffMonoidMorphism.eq_mfderiv_of_map_mulInvariantExp`: the derivative is the only
  `ℂ`-linear map with this property.

## References

* C. Birkenhake and H. Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren 302, Springer
  (2004), §1.2, for homomorphisms of complex tori.
* Stanford VIGRE notes, *Complex theory of abelian varieties* (2004), Theorem 1.8 and § 1.2,
  pp. 2–4, <https://math.stanford.edu/~conrad/vigregroup/vigre04/abvaran.pdf>.
-/

public section

noncomputable section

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

variable [IsMulCommutative G] [IsMulCommutative G']

/-- The derivative at the identity of a holomorphic homomorphism takes the kernel of the exponential
into the kernel of the exponential. -/
theorem mfderiv_mem_ker_mulInvariantExpAddMonoidHom
    (γ : ContMDiffMonoidMorphism 𝓘(ℂ, E) 𝓘(ℂ, E') ω G G') {v : E}
    (hv : v ∈ (mulInvariantExpAddMonoidHom 𝓘(ℝ, E) G).ker) :
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') γ 1 v : E') ∈ (mulInvariantExpAddMonoidHom 𝓘(ℝ, E') G').ker :=
  (mem_ker_mulInvariantExpAddMonoidHom (I := 𝓘(ℝ, E')) (G := G')).2 <|
    (γ.map_mulInvariantExp_complex v).symm.trans <| by
    rw [mem_ker_mulInvariantExpAddMonoidHom.1 hv, map_one]

variable [PreconnectedSpace G]

/-- The homomorphism `G → G'` that a linear map `F` preserving the kernels of the exponentials
induces, by `exp v ↦ exp (F v)`. -/
private def homOfLinearMap (F : E →ₗ[ℂ] E')
    (hF : ∀ v ∈ (mulInvariantExpAddMonoidHom 𝓘(ℝ, E) G).ker,
      F v ∈ (mulInvariantExpAddMonoidHom 𝓘(ℝ, E') G').ker) : G →* G' :=
  MonoidHom.toAdditive.symm <| (mulInvariantExpAddMonoidHom 𝓘(ℝ, E) G).liftOfSurjective
    mulInvariantExpAddMonoidHom_surjective
    ⟨(mulInvariantExpAddMonoidHom 𝓘(ℝ, E') G').comp F.toAddMonoidHom, hF⟩

private theorem homOfLinearMap_mulInvariantExp (F : E →ₗ[ℂ] E')
    (hF : ∀ v ∈ (mulInvariantExpAddMonoidHom 𝓘(ℝ, E) G).ker,
      F v ∈ (mulInvariantExpAddMonoidHom 𝓘(ℝ, E') G').ker) (v : E) :
    homOfLinearMap F hF (mulInvariantExp (I := 𝓘(ℝ, E)) (v : GroupLieAlgebra 𝓘(ℝ, E) G)) =
      mulInvariantExp (I := 𝓘(ℝ, E')) (F v : GroupLieAlgebra 𝓘(ℝ, E') G') := by
  have h := (mulInvariantExpAddMonoidHom 𝓘(ℝ, E) G).liftOfRightInverse_comp_apply _
    (Function.rightInverse_surjInv mulInvariantExpAddMonoidHom_surjective)
    ⟨(mulInvariantExpAddMonoidHom 𝓘(ℝ, E') G').comp F.toAddMonoidHom, hF⟩ v
  rw [mulInvariantExpAddMonoidHom_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    mulInvariantExpAddMonoidHom_apply] at h
  rw [homOfLinearMap, MonoidHom.toAdditive_symm_apply_apply, h, toMul_ofMul]

/-- **Holomorphic homomorphisms are the linear maps preserving the exponential kernels.** For
commutative complex Lie groups `G` and `G'` with `G` preconnected, differentiation at the identity
identifies the holomorphic homomorphisms `γ : G → G'` with the `ℂ`-linear maps `F : E → E'` that
take the kernel of `exp : E → G` into the kernel of `exp : E' → G'`. For complex tori these kernels
are the lattices. -/
def mfderivKerEquiv :
    ContMDiffMonoidMorphism 𝓘(ℂ, E) 𝓘(ℂ, E') ω G G' ≃
      {F : E →ₗ[ℂ] E' // ∀ v ∈ (mulInvariantExpAddMonoidHom 𝓘(ℝ, E) G).ker,
        F v ∈ (mulInvariantExpAddMonoidHom 𝓘(ℝ, E') G').ker} where
  -- The tangent spaces at the identity are by definition the model spaces.
  toFun γ := ⟨(mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') γ 1).toLinearMap,
    fun _ ↦ γ.mfderiv_mem_ker_mulInvariantExpAddMonoidHom⟩
  invFun F :=
    { toMonoidHom := homOfLinearMap F.val F.property
      contMDiff_toFun := by
        have : FiniteDimensional ℂ E := .of_restrictScalars_finite ℝ ℂ E
        refine ((isLocalDiffeomorph_mulInvariantExp_complex (E := E) (G := G)
          ω).contMDiff_comp_iff (mulInvariantExp_surjective (I := 𝓘(ℝ, E)) (G := G)) le_rfl).1 ?_
        exact ((contMDiff_mulInvariantExp_complex (E := E') (G := G') ω).comp
          F.val.toContinuousLinearMap.contMDiff).congr
            (homOfLinearMap_mulInvariantExp F.val F.property) }
  left_inv γ := DFunLike.ext _ _ fun x ↦ by
    obtain ⟨v, rfl⟩ := mulInvariantExp_surjective (I := 𝓘(ℝ, E)) (G := G) x
    exact (homOfLinearMap_mulInvariantExp (E := E) _ _ v).trans
      (γ.map_mulInvariantExp_complex v).symm
  right_inv F := Subtype.ext <| LinearMap.ext fun v ↦ (eq_mfderiv_of_map_mulInvariantExp _
    (fun w ↦ (homOfLinearMap_mulInvariantExp F.val F.property w).symm) v).symm

/-- The linear map of a holomorphic homomorphism is its derivative at the identity. -/
@[simp]
theorem mfderivKerEquiv_apply_coe_apply (γ : ContMDiffMonoidMorphism 𝓘(ℂ, E) 𝓘(ℂ, E') ω G G')
    (v : E) : (mfderivKerEquiv γ).val v = mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') γ 1 v :=
  (rfl)

/-- The holomorphic homomorphism of a linear map `F` that preserves the kernels of the exponentials
sends `exp v` to `exp (F v)`. -/
@[simp]
theorem mfderivKerEquiv_symm_apply_mulInvariantExp
    (F : {F : E →ₗ[ℂ] E' // ∀ v ∈ (mulInvariantExpAddMonoidHom 𝓘(ℝ, E) G).ker,
      F v ∈ (mulInvariantExpAddMonoidHom 𝓘(ℝ, E') G').ker}) (v : E) :
    mfderivKerEquiv.symm F
        (mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) (v : GroupLieAlgebra 𝓘(ℝ, E) G)) =
      mulInvariantExp (I := 𝓘(ℝ, E')) (G := G') (F.val v : GroupLieAlgebra 𝓘(ℝ, E') G') :=
  homOfLinearMap_mulInvariantExp F.val F.property v

end ContMDiffMonoidMorphism
