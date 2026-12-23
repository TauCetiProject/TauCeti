/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
import Mathlib.LinearAlgebra.Projection
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic

/-!
# Invariant subspaces of the adjoint representation as normed representations

Let `K` be a subgroup of a finite-dimensional real Lie group `G`, and let `𝔪` be a subspace of the
Lie algebra `𝔤 = GroupLieAlgebra I G` invariant under the adjoint action of `K`, given as a
subrepresentation of `Ad ∘ (K ↪ G)`. The Lie algebra is the model space `E` by definition, but it
carries no norm. This file reads `𝔪` in `E` (`TauCeti.Lie.modelSubmodule`), where it is a
finite-dimensional normed space, and packages the actions of `K` on it and on its dual as smooth
linear actions, as needed to build associated bundles `G ×_K (𝔪* × V)`:

* `Ad_k` restricts to a continuous linear operator on `𝔪` (`TauCeti.Lie.adjointModelSubmodule`),
  which depends smoothly on `k` for every smooth structure on `K` acting smoothly on `G`
  (`TauCeti.Lie.contMDiff_adjointModelSubmodule`);
* `K` acts on the continuous dual of `𝔪` by the coadjoint action `k • a = a ∘ Ad_{k⁻¹}`
  (`TauCeti.Lie.strongDualCoadjointAction`), the dual representation of `𝔪` read on continuous
  linear forms (`TauCeti.Lie.dualMap_strongDualCoadjointAction_smul`), and this action is smooth
  (`TauCeti.Lie.contMDiffSMul_strongDualCoadjointAction`).

## Main definitions

* `TauCeti.Lie.modelSubmodule`: a subspace of the Lie algebra, read in the model space.
* `TauCeti.Lie.adjointModelSubmodule`: the adjoint action on an invariant subspace.
* `TauCeti.Lie.strongDualCoadjointAction`: the coadjoint action on its continuous dual.

## Main results

* `TauCeti.Lie.contMDiff_adjointModelSubmodule`,
  `TauCeti.Lie.contMDiffSMul_strongDualCoadjointAction`: both actions are smooth.
* `TauCeti.Lie.adjointModelSubmodule_eq_id`, `TauCeti.Lie.strongDualCoadjointAction_smul_eq_self`:
  both actions are trivial for a commutative group.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace Lie

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- A subspace of the Lie algebra `GroupLieAlgebra I G`, read in the model space `E`. The Lie
algebra is `E` by definition but carries no norm, while a subspace of `E` is a normed space; this
is the same set of vectors, with the same linear structure
(`TauCeti.Lie.modelSubmoduleEquiv`). -/
def modelSubmodule (S : Submodule ℝ (GroupLieAlgebra I G)) : Submodule ℝ E :=
  S

@[simp]
theorem mem_modelSubmodule {S : Submodule ℝ (GroupLieAlgebra I G)} {ξ : E} :
    ξ ∈ modelSubmodule S ↔ (ξ : GroupLieAlgebra I G) ∈ S :=
  Iff.rfl

/-- A subspace of the Lie algebra and its reading in the model space have the same vectors: the
linear equivalence `modelSubmodule S ≃ₗ[ℝ] S` fixing every vector. -/
def modelSubmoduleEquiv (S : Submodule ℝ (GroupLieAlgebra I G)) :
    modelSubmodule S ≃ₗ[ℝ] S :=
  LinearEquiv.refl ℝ S

/-- The equivalence `modelSubmodule S ≃ₗ[ℝ] S` fixes every vector. -/
@[simp]
theorem coe_modelSubmoduleEquiv_apply (S : Submodule ℝ (GroupLieAlgebra I G))
    (ξ : modelSubmodule S) :
    (modelSubmoduleEquiv S ξ : GroupLieAlgebra I G) = (ξ : E) :=
  (rfl)

/-- The inverse of the equivalence `modelSubmodule S ≃ₗ[ℝ] S` fixes every vector. -/
@[simp]
theorem coe_modelSubmoduleEquiv_symm_apply (S : Submodule ℝ (GroupLieAlgebra I G)) (ξ : S) :
    ((modelSubmoduleEquiv S).symm ξ : E) = (ξ : GroupLieAlgebra I G) :=
  (rfl)

variable [LieGroup I ∞ G] [FiniteDimensional ℝ E] {K : Subgroup G}
  {𝔪 : Subrepresentation ((adjointRepresentation ℝ I G).comp K.subtype)}

omit [FiniteDimensional ℝ E] in
/-- An invariant subspace is preserved by `Ad_k` for `k ∈ K`. -/
theorem adjointContinuousLinearMap_mem_toSubmodule (k : K) {ξ : GroupLieAlgebra I G}
    (hξ : ξ ∈ 𝔪.toSubmodule) : adjointContinuousLinearMap (I := I) (k : G) ξ ∈ 𝔪.toSubmodule := by
  have h := 𝔪.apply_mem_toSubmodule k hξ
  rwa [MonoidHom.comp_apply, adjointRepresentation_apply] at h

omit [FiniteDimensional ℝ E] in
/-- On an invariant subspace, the subrepresentation acts by `Ad_k`. -/
theorem coe_toRepresentation_apply_eq_adjointContinuousLinearMap (k : K) (ξ : 𝔪.toSubmodule) :
    ((𝔪.toRepresentation k ξ : 𝔪.toSubmodule) : GroupLieAlgebra I G) =
      adjointContinuousLinearMap (I := I) (k : G) ξ := by
  have h := (Subrepresentation.toRepresentation_apply_coe (g := k) (v := ξ)
    (w := 𝔪.toRepresentation k ξ)).1 rfl
  rw [MonoidHom.comp_apply, adjointRepresentation_apply] at h
  exact h.symm

/-- The adjoint action `Ad_k` of `k ∈ K` on an invariant subspace `𝔪` of the Lie algebra, as a
continuous linear operator on the normed space `𝔪`. -/
def adjointModelSubmodule (𝔪 : Subrepresentation ((adjointRepresentation ℝ I G).comp K.subtype))
    (k : K) : modelSubmodule (I := I) 𝔪.toSubmodule →L[ℝ] modelSubmodule (I := I) 𝔪.toSubmodule :=
  LinearMap.toContinuousLinearMap ((modelSubmoduleEquiv 𝔪.toSubmodule).symm.conj
    (𝔪.toRepresentation k))

/-- On `𝔪`, `Ad_k` is the subrepresentation `𝔪` acting by `k`. -/
theorem adjointModelSubmodule_apply (k : K) (ξ : modelSubmodule (I := I) 𝔪.toSubmodule) :
    adjointModelSubmodule 𝔪 k ξ = (modelSubmoduleEquiv 𝔪.toSubmodule).symm
      (𝔪.toRepresentation k (modelSubmoduleEquiv 𝔪.toSubmodule ξ)) := by
  rw [adjointModelSubmodule, LinearMap.coe_toContinuousLinearMap', LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_symm]

/-- On `𝔪`, read in the model space `E`, `Ad_k` acts as `Ad_k` on the Lie algebra. The `show`
reads the model space `E` as the Lie algebra `GroupLieAlgebra I G`. -/
@[simp]
theorem coe_adjointModelSubmodule_apply (k : K) (ξ : modelSubmodule (I := I) 𝔪.toSubmodule) :
    (adjointModelSubmodule 𝔪 k ξ : E) =
      adjointContinuousLinearMap (I := I) (k : G) (show GroupLieAlgebra I G from (ξ : E)) := by
  rw [adjointModelSubmodule_apply, coe_modelSubmoduleEquiv_symm_apply,
    coe_toRepresentation_apply_eq_adjointContinuousLinearMap, coe_modelSubmoduleEquiv_apply]

/-- `Ad_1` is the identity on `𝔪`. -/
@[simp]
theorem adjointModelSubmodule_one :
    adjointModelSubmodule 𝔪 1 = ContinuousLinearMap.id ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) :=
  ContinuousLinearMap.ext fun ξ ↦ by
    rw [adjointModelSubmodule_apply, map_one, one_apply_eq_self, LinearEquiv.symm_apply_apply,
      ContinuousLinearMap.id_apply]

/-- On `𝔪`, `Ad_{kl} = Ad_k ∘ Ad_l`. -/
theorem adjointModelSubmodule_mul (k l : K) :
    adjointModelSubmodule 𝔪 (k * l) = adjointModelSubmodule 𝔪 k ∘L adjointModelSubmodule 𝔪 l :=
  ContinuousLinearMap.ext fun ξ ↦ by
    rw [ContinuousLinearMap.comp_apply, adjointModelSubmodule_apply, adjointModelSubmodule_apply,
      adjointModelSubmodule_apply, map_mul, mul_apply_eq_comp, LinearEquiv.apply_symm_apply]

/-- For a commutative group, `Ad_k` is the identity on `𝔪`. -/
@[simp]
theorem adjointModelSubmodule_eq_id [IsMulCommutative G] (k : K) :
    adjointModelSubmodule 𝔪 k = ContinuousLinearMap.id ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) :=
  ContinuousLinearMap.ext fun ξ ↦ Subtype.ext <| by
    rw [coe_adjointModelSubmodule_apply, adjointContinuousLinearMap_eq_id]
    -- Both sides are `ξ`, read in the model space `E`.
    rfl

/-- The **coadjoint action on the dual of an invariant subspace**: `K` acts on the continuous dual
of an `Ad(K)`-invariant subspace `𝔪` of the Lie algebra by `k • a = a ∘ Ad_{k⁻¹}`. -/
@[instance_reducible]
def strongDualCoadjointAction
    (𝔪 : Subrepresentation ((adjointRepresentation ℝ I G).comp K.subtype)) :
    DistribMulAction K (StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule)) where
  smul k a := a ∘L adjointModelSubmodule 𝔪 k⁻¹
  -- In `one_smul` and `mul_smul`, `change` unfolds the `smul` field above.
  one_smul a := by
    change a ∘L adjointModelSubmodule 𝔪 1⁻¹ = a
    rw [inv_one, adjointModelSubmodule_one, ContinuousLinearMap.comp_id]
  mul_smul k l a := by
    change a ∘L adjointModelSubmodule 𝔪 (k * l)⁻¹ =
      (a ∘L adjointModelSubmodule 𝔪 l⁻¹) ∘L adjointModelSubmodule 𝔪 k⁻¹
    rw [mul_inv_rev, adjointModelSubmodule_mul, ContinuousLinearMap.comp_assoc]
  smul_zero k := ContinuousLinearMap.ext fun v ↦ rfl
  smul_add k a b := ContinuousLinearMap.ext fun v ↦ rfl

/-- The coadjoint action on the dual of `𝔪`: `(k • a) ξ = a (Ad_{k⁻¹} ξ)`. -/
@[simp]
theorem strongDualCoadjointAction_smul_apply (k : K)
    (a : StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule))
    (ξ : modelSubmodule (I := I) 𝔪.toSubmodule) :
    letI := strongDualCoadjointAction 𝔪
    (k • a) ξ = a (adjointModelSubmodule 𝔪 k⁻¹ ξ) :=
  (rfl)

/-- For a commutative group, the coadjoint action on the dual of `𝔪` is trivial. -/
@[simp]
theorem strongDualCoadjointAction_smul_eq_self [IsMulCommutative G] (k : K)
    (a : StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule)) :
    letI := strongDualCoadjointAction 𝔪
    k • a = a :=
  ContinuousLinearMap.ext fun ξ ↦ by
    rw [strongDualCoadjointAction_smul_apply, adjointModelSubmodule_eq_id,
      ContinuousLinearMap.id_apply]

/-- Read on linear forms on `𝔪` through `TauCeti.Lie.modelSubmoduleEquiv`, the coadjoint action
of `K` on the continuous dual of `𝔪` is the dual representation of `𝔪`. -/
theorem dualMap_strongDualCoadjointAction_smul (k : K)
    (a : StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule)) :
    letI := strongDualCoadjointAction 𝔪
    (modelSubmoduleEquiv 𝔪.toSubmodule).symm.dualMap
        ((k • a : StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule)) :
          modelSubmodule (I := I) 𝔪.toSubmodule →ₗ[ℝ] ℝ) =
      𝔪.toRepresentation.dual k ((modelSubmoduleEquiv 𝔪.toSubmodule).symm.dualMap
        (a : modelSubmodule (I := I) 𝔪.toSubmodule →ₗ[ℝ] ℝ)) := by
  ext ξ
  simp [adjointModelSubmodule_apply, Module.Dual.transpose_apply]

/-! ### Smoothness of the coadjoint action on the dual of an invariant subspace -/

section Smooth

variable {FK HK : Type*} [NormedAddCommGroup FK] [NormedSpace ℝ FK] [TopologicalSpace HK]
  {J : ModelWithCorners ℝ FK HK} [ChartedSpace HK K] [ContMDiffSMul J I ∞ K G]

/-- The adjoint action of `K` on an invariant subspace of the Lie algebra depends smoothly on the
group element, for every smooth structure on `K` acting smoothly on `G`. -/
theorem contMDiff_adjointModelSubmodule :
    ContMDiff J 𝓘(ℝ, modelSubmodule (I := I) 𝔪.toSubmodule →L[ℝ]
      modelSubmodule (I := I) 𝔪.toSubmodule) ∞ (adjointModelSubmodule 𝔪) := by
  set S := modelSubmodule (I := I) 𝔪.toSubmodule
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
  set P : E →L[ℝ] S := LinearMap.toContinuousLinearMap (S.projectionOnto C hC)
  -- On `𝔪`, `Ad_k` is the projection of `Ad_k` composed with the inclusion. The `show`s below read
  -- `Ad_k` and its values on the Lie algebra `GroupLieAlgebra I G` in its model space `E`, and
  -- `ξ ∈ 𝔪 ⊆ E` as an element of the Lie algebra.
  have h : ContMDiff J 𝓘(ℝ, S →L[ℝ] S) ∞ fun k : K ↦
      P ∘L (show E →L[ℝ] E from adjointContinuousLinearMap (I := I) (k : G)) ∘L S.subtypeL :=
    contMDiff_const.clm_comp
      ((contMDiff_adjointContinuousLinearMap.comp
        (SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I' := J) K)).clm_comp contMDiff_const)
  refine h.congr fun k ↦ ContinuousLinearMap.ext fun ξ ↦ ?_
  have hξ : (show E from adjointContinuousLinearMap (I := I) (k : G)
      (show GroupLieAlgebra I G from (ξ : E))) = (adjointModelSubmodule 𝔪 k ξ : E) :=
    (coe_adjointModelSubmodule_apply k ξ).symm
  -- `change` unfolds the composite `P ∘L Ad_k ∘L S.subtypeL` applied to `ξ`.
  change adjointModelSubmodule 𝔪 k ξ = P (show E from adjointContinuousLinearMap (I := I) (k : G)
    (show GroupLieAlgebra I G from (ξ : E)))
  rw [hξ]
  exact (Submodule.projectionOnto_apply_left hC _).symm

/-- **The coadjoint action on the dual of an invariant subspace is smooth.** -/
theorem contMDiffSMul_strongDualCoadjointAction [LieGroup J ∞ K] :
    letI := strongDualCoadjointAction 𝔪
    ContMDiffSMul J 𝓘(ℝ, StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule)) ∞ K
      (StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule)) :=
  letI := strongDualCoadjointAction 𝔪
  ⟨contMDiff_snd.clm_comp
    ((contMDiff_adjointModelSubmodule.comp (contMDiff_inv J ∞)).comp contMDiff_fst)⟩

end Smooth

end Lie
end TauCeti
