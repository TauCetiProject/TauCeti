/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Geometry.Lie.Subgroup.Differential
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Geometry.Lie.Subgroup.Kernel

/-!
# The Lie algebra of a subgroup in the complexified Lie algebra of the group

Let `K` be a subgroup of a real Lie group `G`, itself a Lie group for its subspace topology, with
Lie algebras `𝔨` and `𝔤`. The differential of the inclusion of `K` in `G` gives a homomorphism of
real Lie algebras from `𝔨` to the complexification `𝔤_ℂ`. This is the homomorphism along which a
`(𝔤, K)`-module is compatible with the action of `K`.

## Main definitions

* `TauCeti.complexLieSubtype`: the homomorphism `𝔨 → 𝔤_ℂ`, `X ↦ 1 ⊗ dι X`.

## Main results

* `TauCeti.complexLieSubtype_injective`: it is injective.
* `TauCeti.coe_liftBaseChange_complexLieSubtype`: its extension `𝔨_ℂ → 𝔤_ℂ` is the complexification
  of the differential.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {K : Subgroup G} [ChartedSpace H' K] [LieGroup J ∞ K]

variable (I J K) in
/-- **The Lie algebra of `K` in the complexified Lie algebra of `G`**: `X ↦ 1 ⊗ dι X`, for `ι` the
inclusion of the subgroup `K` in `G`. -/
def complexLieSubtype : GroupLieAlgebra J K →ₗ⁅ℝ⁆ ℂ ⊗[ℝ] GroupLieAlgebra I G :=
  (LieAlgebra.includeRight ℝ (GroupLieAlgebra I G) ℂ).comp
    ((ContinuousMonoidHom.subgroupSubtype K).toContMDiffMonoidMorphism J I).groupLieAlgebraLieHom

/-- The homomorphism `𝔨 → 𝔤_ℂ` sends `X` to `1 ⊗ dι X`. -/
@[simp]
theorem complexLieSubtype_apply (X : GroupLieAlgebra J K) :
    complexLieSubtype I J K X = 1 ⊗ₜ K.subtype.groupLieAlgebraMap J I X := by
  have h : ((ContinuousMonoidHom.subgroupSubtype K).toContMDiffMonoidMorphism J I).toMonoidHom =
      K.subtype := MonoidHom.ext fun k ↦ by simp
  rw [complexLieSubtype, LieHom.comp_apply, LieAlgebra.includeRight_apply,
    ContMDiffMonoidMorphism.coe_groupLieAlgebraLieHom, h]

/-- The linear map underlying `𝔨 → 𝔤_ℂ` is the differential of the inclusion, followed by
`X ↦ 1 ⊗ X`. -/
theorem coe_complexLieSubtype : (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _) =
    (LieAlgebra.includeRight ℝ (GroupLieAlgebra I G) ℂ).toLinearMap ∘ₗ
      (K.subtype.groupLieAlgebraMap J I).toLinearMap :=
  LinearMap.ext fun X ↦ (complexLieSubtype_apply X).trans (LieAlgebra.includeRight_apply ..).symm

/-- The complexification of `𝔨 → 𝔤_ℂ` is the complexification of the differential of the
inclusion. -/
theorem coe_liftBaseChange_complexLieSubtype :
    ((complexLieSubtype I J K).liftBaseChange ℂ :
        ℂ ⊗[ℝ] GroupLieAlgebra J K →ₗ[ℂ] ℂ ⊗[ℝ] GroupLieAlgebra I G) =
      (K.subtype.groupLieAlgebraMap J I).toLinearMap.baseChange ℂ := by
  ext X
  simp

/-- The homomorphism `𝔨 → 𝔤_ℂ` is injective. -/
theorem complexLieSubtype_injective : Function.Injective (complexLieSubtype I J K) := by
  have : DiscreteTopology (ContinuousMonoidHom.subgroupSubtype K).ker := by
    rw [(MonoidHom.ker_eq_bot_iff _).2 Subtype.val_injective]
    infer_instance
  have hinj : Function.Injective (K.subtype.groupLieAlgebraMap J I) := fun X Y h ↦ by
    rw [MonoidHom.groupLieAlgebraMap_apply, MonoidHom.groupLieAlgebraMap_apply] at h
    exact ContinuousMonoidHom.injective_mfderiv_of_discreteTopology_ker (I := J) (I' := I)
      (ContinuousMonoidHom.subgroupSubtype K) 1 h
  rw [← LieHom.coe_toLinearMap, coe_complexLieSubtype, LieAlgebra.coe_includeRight]
  exact (Module.Flat.tensorProduct_mk_injective ℝ _ ℂ).comp hinj

end TauCeti
