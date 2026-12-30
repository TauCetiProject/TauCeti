/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.ContinuousMap
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Connecting
import TauCeti.CategoryTheory.Sites.EpiMono
import TauCeti.Topology.Algebra.Group.Quotient.RightRel

/-!
# Exact sequences of sheaves of continuous maps to topological groups

Let `F : C ⥤ TopCat` be a functor giving an underlying space to each object of a site `(C, J)`, and
let `H' ≤ H` be subgroups of a topological group such that `H'` is normal and open in `H`. This file
shows that the sequence `1 → C(F -, H') → C(F -, H) → C(F -, H ⧸ H') → 1` of sheaves of groups is
exact. So `CategoryTheory.Sheaf.NonabelianH1.connecting` and the exact sequence of nonabelian
cohomology apply to it.

## Main results

* `ContinuousMap.isGroupExtension_yonedaGrpSheafMap_subgroupInclusion`: the exact sequence for a
  normal open subgroup.
-/

public section

open CategoryTheory CategoryTheory.Sheaf Topology TauCeti

universe w w' v u

namespace ContinuousMap

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {F : C ⥤ TopCat.{w}}
  {G : Type w'} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The exact sequence of an open normal subgroup.** If `H' ≤ H` are subgroups of `G` such that
`H'` is normal and open in `H`, then `1 → C(F -, H') → C(F -, H) → C(F -, H ⧸ H') → 1` is an exact
sequence of sheaves of groups. For the levels `N` and `K` given by `H'` and `H`, this is the
hypothesis of `CategoryTheory.Sheaf.MulActionSheaf.levelTowerQuotientAction`. -/
theorem isGroupExtension_yonedaGrpSheafMap_subgroupInclusion {H' H : Subgroup G} (h : H' ≤ H)
    [(H'.subgroupOf H).Normal] (hH : IsOpen (H'.subgroupOf H : Set H))
    (h₁ : Presheaf.IsSheaf J (yonedaPresheaf F H')) (h₂ : Presheaf.IsSheaf J (yonedaPresheaf F H))
    (h₃ : Presheaf.IsSheaf J (yonedaPresheaf F (H ⧸ H'.subgroupOf H))) :
    IsGroupExtension
      (yonedaGrpSheafMap h₁ h₂ (ContinuousMonoidHom.subgroupInclusion h))
      (yonedaGrpSheafMap h₂ h₃ (QuotientTopGroup.mk (H'.subgroupOf H))) where
  injective _ := injective_app_of_mono _ _
  range_eq_ker U := by
    -- The sections are, by the exposed definition of `yonedaGrpSheaf`, continuous maps with the
    -- pointwise group structure. The morphisms are postcomposition with the inclusion and with the
    -- projection.
    have hker (k : C(F.obj U.unop, H)) :
        (yonedaGrpSheafMap h₂ h₃ (QuotientTopGroup.mk (H'.subgroupOf H))).hom.app U k = 1 ↔
          ∀ x, (k x : G) ∈ H' :=
      ContinuousMap.ext_iff.trans <| forall_congr' fun x ↦
        ((yonedaGrpSheafMap_hom_app_apply _ _ _ U k x).trans
          (QuotientTopGroup.mk_apply _ _)).congr_left.trans <|
            (QuotientGroup.eq_one_iff _).trans Subgroup.mem_subgroupOf
    refine SetLike.ext fun k ↦ MonoidHom.mem_range.trans <| Iff.trans ?_ <|
      (hker k).symm.trans MonoidHom.mem_ker.symm
    have hincl (k' : C(F.obj U.unop, H')) (x : F.obj U.unop) :
        (DFunLike.coe (F := C(F.obj U.unop, H)) ((yonedaGrpSheafMap h₁ h₂
          (ContinuousMonoidHom.subgroupInclusion h)).hom.app U k') x : G) = k' x := by
      rw [yonedaGrpSheafMap_hom_app_apply, ContinuousMonoidHom.subgroupInclusion_apply,
        Subgroup.coe_inclusion]
    refine ⟨?_, fun hk ↦ ⟨(⟨fun x ↦ ⟨_, hk x⟩, by fun_prop⟩ : C(F.obj U.unop, H')),
      ContinuousMap.ext fun x ↦ Subtype.ext (hincl _ x)⟩⟩
    rintro ⟨k' : C(F.obj U.unop, H'), rfl⟩ x
    exact Set.mem_of_eq_of_mem (hincl k' x) (k' x).property
  isLocallySurjective := Presheaf.isLocallySurjective_of_surjective J _ fun U φ ↦ by
    -- As above, sections are continuous maps, and `k⁻¹` is the pointwise inverse.
    obtain ⟨k, rfl⟩ := invCoset_surjective hH φ
    exact ⟨(k⁻¹ : C(F.obj U.unop, H)), ContinuousMap.ext fun x ↦
      (yonedaGrpSheafMap_hom_app_apply _ _ _ U _ x).trans <|
        (QuotientTopGroup.mk_apply _ _).trans (invCoset_apply _ k x).symm⟩

end ContinuousMap
