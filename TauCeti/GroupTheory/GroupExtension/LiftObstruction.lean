/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.Trivial
public import TauCeti.GroupTheory.GroupExtension.Cohomology
public import TauCeti.GroupTheory.GroupExtension.Cohomology.Comap
public import TauCeti.GroupTheory.GroupExtension.Pullback
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction

/-!
# The obstruction to lifting a homomorphism through an extension with abelian kernel

Let `1 → M → E → Q → 1` be an extension with `M` abelian and let `q : G →* Q`. The pullback
`1 → M → G ×_Q E → G → 1` (`GroupExtension.pullback`) induces an action of `G` on `M`, so it has a
class in `H²(G, M)`: the class of the factor set of any normalized section
(`TauCeti.GroupExtension.cohomologyClass_factorSet_eq`). This is
`GroupExtension.liftObstruction S q hact`, where `hact` says that the pullback induces the given
action of `G` on `M`. It vanishes exactly when the pullback splits, that is, exactly when `q` lifts
to a homomorphism `G →* E` (`GroupExtension.liftObstruction_eq_zero_iff`).

If `S` induces an action of `Q` on `M`, then `hact` is `GroupExtension.InducesAction.pullback`. For
a central extension the action of `G` is trivial
(`GroupExtension.inducesAction_pullback_of_le_center`). Two
lifts then differ by a unique homomorphism `G →* M`
(`GroupExtension.existsUnique_monoidHom_of_lifts`).

## Main definitions

* `GroupExtension.liftObstruction S q hact`: the class in `H²(G, M)` of the pullback of the
  extension `S` along `q`.

## Main results

* `GroupExtension.liftObstruction_eq_cohomologyClass_factorSet`: the class may be read off any
  normalized section of the pullback.
* `GroupExtension.liftObstruction_eq_zero_iff`: **the class vanishes exactly when `q` lifts.**
* `GroupExtension.existsUnique_monoidHom_of_lifts`: for a central extension, two lifts differ by
  a unique homomorphism to the kernel.
* `GroupExtension.liftObstruction_comp`: **naturality of the class under pullback.**
* `GroupExtension.InducesAction.index_map_nsmul_cohomologyClass_eq_zero`: the class of an extension
  is killed by the index of the image of any subgroup that meets the kernel trivially.
-/

public section

namespace GroupExtension

open groupCohomology TauCeti TauCeti.GroupExtension

section Lifts

attribute [local instance] trivialMulDistribMulAction

variable {M E Q G : Type*} [Group M] [Group E] [Group Q] [Group G]
  (S : GroupExtension M E Q) (hS : S.inl.range ≤ Subgroup.center E) (q : G →* Q)

include hS

/-- The pullback of a central extension induces the trivial action of `G` on the kernel. -/
theorem inducesAction_pullback_of_le_center :
    InducesAction (S.pullback q) :=
  (inducesAction_iff_smul_eq_self (S.range_pullback_inl_le_center q hS)).2 fun _ _ => rfl

/-- **Two lifts differ by a unique homomorphism to the kernel.** If `ℓ₁` and `ℓ₂` both lift `q`
through the central extension `S`, there is exactly one homomorphism `χ : G →* M` with
`ℓ₂ g = S.inl (χ g) * ℓ₁ g` for all `g`. -/
theorem existsUnique_monoidHom_of_lifts {ℓ₁ ℓ₂ : G →* E} (h₁ : S.rightHom.comp ℓ₁ = q)
    (h₂ : S.rightHom.comp ℓ₂ = q) :
    ∃! χ : G →* M, ∀ g, ℓ₂ g = S.inl (χ g) * ℓ₁ g :=
  MonoidHom.existsUnique_eq_mul_of_comp_eq S.inl_injective hS S.range_inl_eq_ker_rightHom.symm
    (h₁.trans h₂.symm)

end Lifts

section Obstruction

variable {M G : Type} {E Q : Type*} [CommGroup M] [Group E] [Group Q] [Group G]
  [MulDistribMulAction G M] (S : GroupExtension M E Q) (q : G →* Q)
  (hact : (S.pullback q).InducesAction)

include hact

/-- **The obstruction to lifting `q : G →* Q` through the extension `S`** with abelian kernel `M`:
the class in `H²(G, M)` of the pullback of `S` along `q`, read off the factor set of a normalized
section of the pullback. The action of `G` on `M` is the one that the pullback induces. By
`GroupExtension.liftObstruction_eq_cohomologyClass_factorSet` any normalized section gives the same
class. -/
noncomputable def liftObstruction : H2 (Rep.ofMulDistribMulAction G M) :=
  (factorSet (normalizeSection (S.pullback q).surjInvRightHom) (normalizeSection_one _)
    hact).cohomologyClass

/-- The obstruction is the class of the factor set of any normalized section of the pullback. -/
theorem liftObstruction_eq_cohomologyClass_factorSet (σ : (S.pullback q).Section) (hσ : σ 1 = 1) :
    S.liftObstruction q hact = (factorSet σ hσ hact).cohomologyClass :=
  cohomologyClass_factorSet_eq _ _ _ _ _

/-- **The obstruction vanishes exactly when `q` lifts through `S`.** -/
theorem liftObstruction_eq_zero_iff :
    S.liftObstruction q hact = 0 ↔ ∃ ℓ : G →* E, S.rightHom.comp ℓ = q := by
  -- The class vanishes exactly when the pullback splits, and its splittings are the lifts of `q`.
  rw [← S.nonempty_splitting_pullback_iff q, liftObstruction]
  exact (GroupExtension.Section.nonempty_splitting_iff_cohomologyClass_factorSet_eq_zero
    _ (normalizeSection_one _) hact).symm

end Obstruction

section Naturality

variable {M G G' : Type} {E Q : Type*} [CommGroup M] [Group E] [Group Q] [Group G] [Group G']
  [MulDistribMulAction G M] [MulDistribMulAction G' M] (S : GroupExtension M E Q) (q : G →* Q)
  (f : G' →* G) (hact : (S.pullback q).InducesAction)
  (hact' : (S.pullback (q.comp f)).InducesAction)

/-- **Naturality of the lifting obstruction under pullback**: the obstruction to lifting
`q.comp f` through `S` is the image of the obstruction to lifting `q` under the map
`H²(G, M) → H²(G', M)` induced by `f` and the identity of `M`
(`TauCeti.Rep.resOfMulDistribMulActionHom`). -/
theorem liftObstruction_comp :
    S.liftObstruction (q.comp f) hact' =
      groupCohomology.map f (Rep.resOfMulDistribMulActionHom f
        (S.smul_eq_smul_of_inducesAction_pullback q f hact hact')) 2
        (S.liftObstruction q hact) := by
  set σ := normalizeSection (S.pullback q).surjInvRightHom
  have hσ : σ 1 = 1 := normalizeSection_one _
  rw [S.liftObstruction_eq_cohomologyClass_factorSet (q.comp f) hact' _
      (S.pullbackSectionComap_apply_one q f hσ),
    S.liftObstruction_eq_cohomologyClass_factorSet q hact σ hσ,
    ← FactorSet.cohomologyClass_comap]
  congr 1
  ext p
  rw [FactorSet.comap_apply, coe_factorSet, coe_factorSet, factorSetFun_pullbackSectionComap]

end Naturality

section PullbackClass

variable {M G H : Type} {E : Type*} [CommGroup M] [Group G] [Group H] [Group E]
  [MulDistribMulAction G M] [MulDistribMulAction H M]
  (S : GroupExtension M E G) (q : H →* G) (hS : S.InducesAction)
  (hq : (S.pullback q).InducesAction) (σ : S.Section) (hσ : σ 1 = 1)

/-- The obstruction to lifting the identity is the class of the original extension. -/
theorem liftObstruction_id_eq_cohomologyClass_factorSet :
    S.liftObstruction (MonoidHom.id G) (hS.pullback (MonoidHom.id G)) =
      (factorSet σ hσ hS).cohomologyClass := by
  let τ := normalizeSection (S.pullback (MonoidHom.id G)).surjInvRightHom
  rw [liftObstruction_eq_cohomologyClass_factorSet _ _ _ τ (normalizeSection_one _)]
  apply (nonempty_equiv_iff_cohomologyClass_factorSet_eq _ _ _ _ _ _).mp
  exact ⟨Equiv.ofMonoidHom (S.pullbackSnd (MonoidHom.id G))
    (S.pullbackSnd_comp_inl _) (S.rightHom_comp_pullbackSnd _)⟩

/-- The class of a pullback is the restriction of the original extension class. -/
theorem liftObstruction_eq_map_cohomologyClass_factorSet :
    S.liftObstruction q hq =
      groupCohomology.map q (TauCeti.Rep.resOfMulDistribMulActionHom q
        (S.smul_eq_smul_of_inducesAction_pullback (MonoidHom.id G) q
          (hS.pullback (MonoidHom.id G)) hq)) 2 (factorSet σ hσ hS).cohomologyClass := by
  rw [← S.liftObstruction_id_eq_cohomologyClass_factorSet hS σ hσ]
  exact S.liftObstruction_comp (MonoidHom.id G) q (hS.pullback (MonoidHom.id G)) hq

end PullbackClass

section Subgroup

variable {M G : Type} {E : Type*} [CommGroup M] [Group G] [Group E] [MulDistribMulAction G M]
  {S : GroupExtension M E G}

/-- **The class of an extension that splits over a subgroup.** If a subgroup `H` of `E` meets the
kernel trivially, then the class of the extension is killed by the index of the image of `H`,
because the extension splits over this image. -/
theorem InducesAction.index_map_nsmul_cohomologyClass_eq_zero (hS : S.InducesAction)
    (σ : S.Section) (hσ : σ 1 = 1) {H : Subgroup E} (h : Disjoint H S.inl.range) :
    (H.map S.rightHom).index • (factorSet σ hσ hS).cohomologyClass = 0 := by
  have hinj : Function.Injective (S.rightHom.subgroupMap H) := by
    rwa [← MonoidHom.ker_eq_bot_iff, Subgroup.ker_subgroupMap, ← S.range_inl_eq_ker_rightHom,
      Subgroup.subgroupOf_eq_bot, disjoint_comm]
  let e := MulEquiv.ofBijective _ ⟨hinj, S.rightHom.subgroupMap_surjective H⟩
  have he (g : H.map S.rightHom) : S.rightHom (e.symm g) = g :=
    (S.rightHom.subgroupMap_apply_coe H (e.symm g)).symm.trans
      (congrArg Subtype.val (MulEquiv.ofBijective_apply_symm_apply _ _))
  have h0 := (S.liftObstruction_eq_zero_iff (H.map S.rightHom).subtype
    (hS.pullback (H.map S.rightHom).subtype)).2 ⟨H.subtype.comp e.symm.toMonoidHom,
      MonoidHom.ext he⟩
  rw [S.liftObstruction_eq_map_cohomologyClass_factorSet _ hS _ σ hσ] at h0
  -- The class vanishes on the image of `H` for the morphism `resOfMulDistribMulActionHom` between
  -- the two forms of the restricted representation, which is the identity of `M`.
  have hid (hq) : TauCeti.Rep.resOfMulDistribMulActionHom (M := M) (H.map S.rightHom).subtype hq =
      CategoryTheory.CategoryStruct.id _ := by
    ext x
    exact Rep.resOfMulDistribMulActionHom_hom_apply (M := M) _ _ x
  exact groupCohomology.index_nsmul_eq_zero_of_map_eq_zero _ ((congrArg
    (fun φ ↦ groupCohomology.map (H.map S.rightHom).subtype φ 2 _) (hid _).symm).trans h0)

end Subgroup

end GroupExtension
