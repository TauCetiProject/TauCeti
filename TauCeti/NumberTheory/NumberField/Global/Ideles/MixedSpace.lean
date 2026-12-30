/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteOpenSubgroup

/-!
# The ideles with archimedean part in the mixed space

For a number field `K`, the infinite adele ring is the mixed space `ℝ^r₁ × ℂ^r₂`. This file writes
the idele group as the product of the unit group of the mixed space and the group of finite ideles.
The unit group of the mixed space is a real Lie group, as the unit group of a real Banach algebra,
so this presents the ideles as the product of a real Lie group and a nonarchimedean group. This is
the form in which `GL₁(𝔸_K)` appears in the theory of automorphic forms.

## Main definitions

* `TauCeti.GlobalNumberFields.ideleEquivMixedSpace`: the isomorphism of topological groups from the
  ideles to the units of the mixed space times the finite ideles.
* `TauCeti.GlobalNumberFields.principalMixedSubgroup`: the image of `Kˣ` in that group.

## Main results

* `TauCeti.GlobalNumberFields.finiteIndex_map_snd_principalMixedSubgroup_sup`: the image of `Kˣ` in
  the finite ideles has finite index modulo every open subgroup.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped NumberField

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-- **The ideles as units of the mixed space times finite ideles.** -/
def ideleEquivMixedSpace : IdeleGroup (𝓞 K) K ≃ₜ*
    (mixedEmbedding.mixedSpace K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ :=
  (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)).trans <|
    (Units.mapContinuousMulEquiv (InfiniteAdeleRing.continuousMulEquivMixedSpace K)).prodCongr
      (.refl _)

variable {K}

/-- The archimedean part of `ideleEquivMixedSpace` is `NumberField.IdeleGroup.toMixedUnits`. -/
@[simp]
theorem ideleEquivMixedSpace_fst (x : IdeleGroup (𝓞 K) K) :
    (ideleEquivMixedSpace K x).1 = IdeleGroup.toMixedUnits (𝓞 K) K x := by
  -- `prodUnits_apply` sees the adele ring as the product that defines it.
  have h := ContinuousMulEquiv.prodUnits_apply (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K) x
  exact Units.ext (by simp [ideleEquivMixedSpace, h])

/-- The finite part of `ideleEquivMixedSpace` is `NumberField.IdeleGroup.toFiniteIdele`. -/
@[simp]
theorem ideleEquivMixedSpace_snd (x : IdeleGroup (𝓞 K) K) :
    (ideleEquivMixedSpace K x).2 = IdeleGroup.toFiniteIdele (𝓞 K) K x := by
  -- `prodUnits_apply` sees the adele ring as the product that defines it.
  have h := ContinuousMulEquiv.prodUnits_apply (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K) x
  exact Units.ext (by simp [ideleEquivMixedSpace, h])

@[simp]
theorem ideleEquivMixedSpace_ofFiniteIdele (t : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    ideleEquivMixedSpace K (IdeleGroup.ofFiniteIdele (𝓞 K) K t) = (1, t) :=
  Prod.ext (Units.ext (by
    rw [ideleEquivMixedSpace_fst, IdeleGroup.coe_toMixedUnits, IdeleGroup.coe_ofFiniteIdele,
      map_one, Units.val_one])) (by simp)

/-- The archimedean ideles are the units of the mixed space. -/
@[simp]
theorem ideleEquivMixedSpace_ofInfiniteIdele (a : (InfiniteAdeleRing K)ˣ) :
    ideleEquivMixedSpace K (IdeleGroup.ofInfiniteIdele (𝓞 K) K a) =
      (Units.map (InfiniteAdeleRing.ringEquiv_mixedSpace K : _ →* _) a, 1) :=
  Prod.ext (Units.ext (by
    rw [ideleEquivMixedSpace_fst, IdeleGroup.coe_toMixedUnits, IdeleGroup.coe_ofInfiniteIdele,
      Units.coe_map, MonoidHom.coe_ofClass])) (by simp)

/-- The idele with given archimedean part in the mixed space and given finite part. -/
theorem ideleEquivMixedSpace_symm_apply
    (p : (mixedEmbedding.mixedSpace K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ) :
    (ideleEquivMixedSpace K).symm p =
      IdeleGroup.ofInfiniteIdele (𝓞 K) K
          (Units.map ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm : _ →* _) p.1) *
        IdeleGroup.ofFiniteIdele (𝓞 K) K p.2 := by
  refine (ideleEquivMixedSpace K).symm_apply_eq.2 ?_
  rw [map_mul, ideleEquivMixedSpace_ofInfiniteIdele, ideleEquivMixedSpace_ofFiniteIdele]
  exact Prod.ext (Units.ext (by simp only [Prod.fst_mul, mul_one, Units.coe_map, MonoidHom.coe_ofClass,
    RingEquiv.apply_symm_apply])) (one_mul _).symm

variable (K) in
/-- The image of the principal ideles `Kˣ` in the units of the mixed space times the finite
ideles. -/
def principalMixedSubgroup :
    Subgroup ((mixedEmbedding.mixedSpace K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ) :=
  (IdeleGroup.principalSubgroup (𝓞 K) K).map (ideleEquivMixedSpace K : _ →* _)

@[simp]
theorem ideleEquivMixedSpace_mem_principalMixedSubgroup {x : IdeleGroup (𝓞 K) K} :
    ideleEquivMixedSpace K x ∈ principalMixedSubgroup K ↔
      x ∈ IdeleGroup.principalSubgroup (𝓞 K) K :=
  Subgroup.mem_map_iff_mem (ideleEquivMixedSpace K).injective

/-- **The principal finite ideles have finite index modulo every open subgroup** of the finite
ideles. For the group of integral units, the index is the class number. -/
theorem finiteIndex_map_snd_principalMixedSubgroup_sup
    (J : OpenSubgroup (FiniteAdeleRing (𝓞 K) K)ˣ) :
    ((principalMixedSubgroup K).map (MonoidHom.snd _ _) ⊔ J).FiniteIndex := by
  refine finiteIndex_of_isOpen_of_totallyPositiveUnits_le
    (Subgroup.isOpen_mono le_sup_right J.isOpen) fun x _ ↦ Subgroup.mem_sup_left ?_
  exact ⟨ideleEquivMixedSpace K (IdeleGroup.unitEmbedding (𝓞 K) K x),
    ideleEquivMixedSpace_mem_principalMixedSubgroup.2 ⟨x, rfl⟩,
    by simp [IdeleGroup.toFiniteIdele_unitEmbedding]⟩

end TauCeti.GlobalNumberFields
