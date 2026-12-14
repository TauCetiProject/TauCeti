/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
public import TauCeti.AlgebraicGeometry.Sites.Nisnevich.EtaleComparison
public import TauCeti.AlgebraicGeometry.Sites.Nisnevich.ZariskiComparison

/-!
# Base change for the Nisnevich comparison morphisms

Let `f : Y ⟶ X` be a morphism of schemes. Base change of étale schemes
`f.smallEtaleBaseChange : X.Etale ⥤ Y.Etale`, `V ↦ V ×_X Y`, sends Nisnevich coverings to
Nisnevich coverings, as Nisnevich coverings are stable under base change
(`TauCeti.AlgebraicGeometry.Scheme.IsNisnevichCovering.of_isPullback`). It is therefore continuous
for the small Nisnevich topologies, which gives the direct image
`AlgebraicGeometry.Scheme.Hom.smallNisnevichPushforward f A` of Nisnevich sheaves along `f`, and,
when it exists, its left adjoint, the inverse image
`AlgebraicGeometry.Scheme.Hom.smallNisnevichPullback f A`. The left adjoint exists for instance
when `f` is étale: postcomposition with `f` is then continuous for the small Nisnevich topologies
and left adjoint to base change
(`AlgebraicGeometry.Scheme.Hom.isRightAdjoint_smallNisnevichPushforward_of_etale`).

This file proves that the comparison morphisms of topoi `X_ét → X_Nis` and `X_Nis → X_Zar` are
compatible with the morphisms induced by `f`, first for direct images and then, by uniqueness of
left adjoints, for inverse images.

* `X_ét → X_Nis`: the direct image along `f` of an étale sheaf, regarded as a Nisnevich sheaf, is
  the Nisnevich direct image of the underlying Nisnevich sheaf
  (`AlgebraicGeometry.Scheme.etaleToNisnevichPushforwardBaseChangeIso`). Both are restriction
  along `f.smallEtaleBaseChange`, so the isomorphism is the identity. Dually, Nisnevich pullback
  followed by étale sheafification is étale sheafification followed by étale pullback
  (`AlgebraicGeometry.Scheme.etaleToNisnevichPullbackBaseChangeIso`).
* `X_Nis → X_Zar`: restricting the Nisnevich direct image to the open subschemes of `X` is the
  Zariski direct image of the restriction to the open subschemes of `Y`
  (`AlgebraicGeometry.Scheme.nisnevichToZariskiPushforwardBaseChangeIso`). Here the two direct
  images are restrictions along two different functors `X.Opens ⥤ Y.Etale`, `U ↦ U ×_X Y` and
  `U ↦ f⁻¹ U`, which are isomorphic
  (`AlgebraicGeometry.Scheme.Hom.opensToEtaleCompSmallEtaleBaseChangeIso`). Dually for the inverse
  images (`AlgebraicGeometry.Scheme.nisnevichToZariskiPullbackBaseChangeIso`).

The Zariski direct and inverse images along `f` are written as Mathlib's
`CategoryTheory.Functor.sheafPushforwardContinuous` and `CategoryTheory.Functor.sheafPullback`
along `TopologicalSpace.Opens.map f.base`. The direct image is by definition Mathlib's
`TopCat.Sheaf.pushforward`, but that name is not reducible, so stating the isomorphisms with it
would block rewriting with the general lemmas about `sheafPushforwardContinuous`.

The corresponding statements for the comparisons `ε` and `a_X` out of the big fppf site are in
`TauCeti/AlgebraicGeometry/Sites/Fppf/EtaleComparison.lean`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.coverPreserving_smallEtaleBaseChange_smallNisnevichTopology`:
  base change of étale schemes preserves Nisnevich coverings.
* `AlgebraicGeometry.Scheme.Hom.smallNisnevichPushforward`,
  `AlgebraicGeometry.Scheme.Hom.smallNisnevichPullback`,
  `AlgebraicGeometry.Scheme.Hom.smallNisnevichAdjunction`: direct and inverse image of Nisnevich
  sheaves along a morphism of schemes.
* `AlgebraicGeometry.Scheme.Hom.isRightAdjoint_smallNisnevichPushforward_of_etale`: along an étale
  morphism the inverse image exists.
* `AlgebraicGeometry.Scheme.Hom.opensToEtaleCompSmallEtaleBaseChangeIso`: `U ×_X Y ≅ f⁻¹ U` as
  étale `Y`-schemes, naturally in the open `U` of `X`.
* `AlgebraicGeometry.Scheme.etaleToNisnevichPushforwardBaseChangeIso`,
  `AlgebraicGeometry.Scheme.etaleToNisnevichPullbackBaseChangeIso`: base change for
  `X_ét → X_Nis`.
* `AlgebraicGeometry.Scheme.nisnevichToZariskiPushforwardBaseChangeIso`,
  `AlgebraicGeometry.Scheme.nisnevichToZariskiPullbackBaseChangeIso`: base change for
  `X_Nis → X_Zar`.

## References

* The Stacks Project, Chapter *Étale Cohomology*, Section *Comparing topologies*.
* F. Morel, V. Voevodsky, *A¹-homotopy theory of schemes*, Publ. Math. IHÉS 90 (1999), §3.1.
-/

public section

universe v' u u'

open CategoryTheory Limits TopologicalSpace TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

namespace Hom

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- Base change of étale schemes along `f : Y ⟶ X` sends Nisnevich coverings of an étale
`X`-scheme `W` to Nisnevich coverings of `W ×_X Y`: for each member `Z ⟶ W`, the square formed by
`Z ×_X Y ⟶ W ×_X Y` over `Z ⟶ W` is a pullback square. -/
theorem coverPreserving_smallEtaleBaseChange_smallNisnevichTopology :
    CoverPreserving (smallNisnevichTopology X) (smallNisnevichTopology Y)
      f.smallEtaleBaseChange where
  cover_preserve {W R} hR := by
    obtain ⟨ι, Z, g, hg, hle⟩ := mem_smallNisnevichTopology_iff.mp hR
    refine GrothendieckTopology.superset_covering _ (Sieve.functorPushforward_monotone _ _ hle) ?_
    rw [Sieve.functorPushforward_ofArrows, ofArrows_mem_smallNisnevichTopology_iff]
    refine hg.of_isPullback (pullback.fst W.hom f) _ (fun i ↦ pullback.fst (Z i).hom f)
      fun i ↦ ?_
    refine IsPullback.of_right (h₁₂ := pullback.snd W.hom f) (h₂₂ := W.hom) (v₁₃ := f) ?_ ?_
      (IsPullback.of_hasPullback W.hom f).flip
    · -- The composites are `pullback.snd (Z i).hom f` and `(Z i).hom`. Rewriting them in the goal
      -- fails, as the goal is not type-correct at instance transparency, so generalize instead.
      have key (a : pullback (Z i).hom f ⟶ Y) (b : (Z i).left ⟶ X)
          (ha : a = pullback.snd (Z i).hom f) (hb : b = (Z i).hom) :
          IsPullback a (pullback.fst (Z i).hom f) f b := by
        subst ha hb
        exact (IsPullback.of_hasPullback (Z i).hom f).flip
      exact key _ _ (pullback.lift_snd _ _ _) (MorphismProperty.Over.w (g i))
    · exact pullback.lift_fst _ _ _

/-- Base change of étale schemes along `f : Y ⟶ X` is continuous for the small Nisnevich
topologies. -/
instance isContinuous_smallEtaleBaseChange_smallNisnevichTopology :
    f.smallEtaleBaseChange.IsContinuous (smallNisnevichTopology X) (smallNisnevichTopology Y) :=
  Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
    f.coverPreserving_smallEtaleBaseChange_smallNisnevichTopology

variable (A : Type u') [Category.{v'} A]

/-- The direct image `f_*` of sheaves on the small Nisnevich site along `f : Y ⟶ X`: the sections
of `f_* F` over an étale `X`-scheme `V` are the sections of `F` over `V ×_X Y`. -/
noncomputable abbrev smallNisnevichPushforward :
    Sheaf (smallNisnevichTopology Y) A ⥤ Sheaf (smallNisnevichTopology X) A :=
  f.smallEtaleBaseChange.sheafPushforwardContinuous A (smallNisnevichTopology X)
    (smallNisnevichTopology Y)

variable [(f.smallNisnevichPushforward A).IsRightAdjoint]

/-- The inverse image `f^*` of sheaves on the small Nisnevich site along `f : Y ⟶ X`, Mathlib's
pullback of sheaves along base change of étale schemes. -/
noncomputable abbrev smallNisnevichPullback :
    Sheaf (smallNisnevichTopology X) A ⥤ Sheaf (smallNisnevichTopology Y) A :=
  f.smallEtaleBaseChange.sheafPullback A (smallNisnevichTopology X) (smallNisnevichTopology Y)

/-- The inverse image of Nisnevich sheaves along `f` is left adjoint to the direct image. -/
noncomputable abbrev smallNisnevichAdjunction :
    f.smallNisnevichPullback A ⊣ f.smallNisnevichPushforward A :=
  f.smallEtaleBaseChange.sheafAdjunctionContinuous A (smallNisnevichTopology X)
    (smallNisnevichTopology Y)

end Hom

/-! ### Postcomposition with an étale morphism -/

namespace Etale

variable {S : Scheme.{u}} (U : S.Etale)

/-- `U.iteratedSliceEquiv.inverse : U.left.Etale ⥤ CategoryTheory.Over U` identifies
`smallNisnevichTopology U.left` with the localized topology `(smallNisnevichTopology S).over U`:
in both, a family is covering when its underlying morphisms of schemes form a Nisnevich covering. -/
instance isDenseSubsite_iteratedSliceEquiv_inverse_smallNisnevichTopology :
    U.iteratedSliceEquiv.inverse.IsDenseSubsite
      (smallNisnevichTopology U.left) ((smallNisnevichTopology S).over U) where
  functorPushforward_mem_iff {W R} := by
    obtain ⟨ι, Z, f, rfl⟩ := R.exists_eq_ofArrows
    rw [Sieve.functorPushforward_ofArrows, GrothendieckTopology.mem_over_iff,
      Sieve.overEquiv_ofArrows, ofArrows_mem_smallNisnevichTopology_iff,
      ofArrows_mem_smallNisnevichTopology_iff]
    simp_rw [iteratedSliceEquiv_inverse_map_left_left]
    exact Iff.rfl

/-- For `U : S.Etale`, postcomposition `U.hom.smallEtaleMap` is continuous for the small Nisnevich
topologies. -/
instance isContinuous_hom_smallEtaleMap_smallNisnevichTopology :
    U.hom.smallEtaleMap.IsContinuous (smallNisnevichTopology U.left) (smallNisnevichTopology S) :=
  have := Functor.isContinuous_comp U.iteratedSliceEquiv.inverse (CategoryTheory.Over.forget U)
    (smallNisnevichTopology U.left) ((smallNisnevichTopology S).over U) (smallNisnevichTopology S)
  Functor.isContinuous_of_iso U.iteratedSliceEquivInverseCompForgetIso
    (smallNisnevichTopology U.left) (smallNisnevichTopology S)

end Etale

namespace Hom

variable {X Y : Scheme.{u}} (j : Y ⟶ X) [Etale j]

/-- Postcomposition `j.smallEtaleMap` along an étale morphism is continuous for the small
Nisnevich topologies. -/
instance isContinuous_smallEtaleMap_smallNisnevichTopology :
    j.smallEtaleMap.IsContinuous (smallNisnevichTopology Y) (smallNisnevichTopology X) :=
  (Etale.mk j).isContinuous_hom_smallEtaleMap_smallNisnevichTopology

/-- For an étale morphism `j`, the direct image of Nisnevich sheaves along `j` has a left adjoint,
the restriction of sheaves along postcomposition `j.smallEtaleMap`, since
`j.smallEtaleMap ⊣ j.smallEtaleBaseChange`. -/
instance isRightAdjoint_smallNisnevichPushforward_of_etale (A : Type u') [Category.{v'} A] :
    (j.smallNisnevichPushforward A).IsRightAdjoint :=
  j.smallEtaleMapBaseChangeAdj.isRightAdjoint_sheafPushforwardContinuous A
    (smallNisnevichTopology Y) (smallNisnevichTopology X)

end Hom

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (A : Type u') [Category.{v'} A]

/-! ### Base change for the comparison `X_ét → X_Nis` -/

/-- **`X_ét → X_Nis` commutes with base change, direct images.** For `f : Y ⟶ X`, regarding the
étale direct image of an étale sheaf on `Y` as a Nisnevich sheaf is the Nisnevich direct image of
the underlying Nisnevich sheaf: both are restriction along `f.smallEtaleBaseChange`. -/
noncomputable def etaleToNisnevichPushforwardBaseChangeIso :
    f.smallEtalePushforward A ⋙ etaleToNisnevichPushforward X A ≅
      etaleToNisnevichPushforward Y A ⋙ f.smallNisnevichPushforward A :=
  -- Both composites send `F` to the sheaf with underlying presheaf
  -- `f.smallEtaleBaseChange.op ⋙ F.obj`, since composing with `(𝟭 _).op` is definitionally the
  -- identity, so `Iso.refl` typechecks.
  Iso.refl _

/-- The components of `etaleToNisnevichPushforwardBaseChangeIso` are identities. -/
@[simp]
theorem etaleToNisnevichPushforwardBaseChangeIso_hom_app_hom
    (F : Sheaf (smallEtaleTopology Y) A) :
    ((etaleToNisnevichPushforwardBaseChangeIso f A).hom.app F).hom = 𝟙 _ := by
  -- The iso is `Iso.refl _`; the two sides differ only in how the presheaf is written.
  ext; rfl

/-- The components of the inverse of `etaleToNisnevichPushforwardBaseChangeIso` are identities. -/
@[simp]
theorem etaleToNisnevichPushforwardBaseChangeIso_inv_app_hom
    (F : Sheaf (smallEtaleTopology Y) A) :
    ((etaleToNisnevichPushforwardBaseChangeIso f A).inv.app F).hom = 𝟙 _ := by
  -- As in `etaleToNisnevichPushforwardBaseChangeIso_hom_app_hom`.
  ext; rfl

section EtaleToNisnevichPullback

variable [HasWeakSheafify (smallEtaleTopology X) A] [HasWeakSheafify (smallEtaleTopology Y) A]
  [(f.smallEtalePushforward A).IsRightAdjoint] [(f.smallNisnevichPushforward A).IsRightAdjoint]

/-- **`X_ét → X_Nis` commutes with base change, inverse images.** For `f : Y ⟶ X`, pulling a
Nisnevich sheaf back along `f` and then sheafifying for the étale topology of `Y` is the same as
sheafifying for the étale topology of `X` and then pulling back along `f`: the left adjoints of the
two composites in `etaleToNisnevichPushforwardBaseChangeIso` agree. -/
noncomputable def etaleToNisnevichPullbackBaseChangeIso :
    f.smallNisnevichPullback A ⋙ etaleToNisnevichPullback Y A ≅
      etaleToNisnevichPullback X A ⋙ f.smallEtalePullback A :=
  ((f.smallNisnevichAdjunction A).comp (etaleToNisnevichAdjunction Y A)).leftAdjointUniq
    (((etaleToNisnevichAdjunction X A).comp (f.smallEtaleAdjunction A)).ofNatIsoRight
      (etaleToNisnevichPushforwardBaseChangeIso f A))

/-- `etaleToNisnevichPullbackBaseChangeIso` is characterized by the units of the two composite
adjunctions: it carries the unit through the small Nisnevich site of `Y` to the unit through the
small étale site of `X`, followed by `etaleToNisnevichPushforwardBaseChangeIso`. -/
@[reassoc]
theorem unit_etaleToNisnevichPullbackBaseChangeIso_hom :
    ((f.smallNisnevichAdjunction A).comp (etaleToNisnevichAdjunction Y A)).unit ≫
        Functor.whiskerRight (etaleToNisnevichPullbackBaseChangeIso f A).hom
          (etaleToNisnevichPushforward Y A ⋙ f.smallNisnevichPushforward A) =
      ((etaleToNisnevichAdjunction X A).comp (f.smallEtaleAdjunction A)).unit ≫
        Functor.whiskerLeft (etaleToNisnevichPullback X A ⋙ f.smallEtalePullback A)
          (etaleToNisnevichPushforwardBaseChangeIso f A).hom := by
  rw [etaleToNisnevichPullbackBaseChangeIso, Adjunction.unit_leftAdjointUniq_hom]
  simp [Adjunction.ofNatIsoRight]

end EtaleToNisnevichPullback

/- Along an étale morphism and for sheaves of `Λ`-modules every hypothesis of
`etaleToNisnevichPullbackBaseChangeIso` is satisfied: étale sheafification exists, and both direct
images have left adjoints. -/
noncomputable example [Etale f] (Λ : Type u) [Ring Λ] :
    f.smallNisnevichPullback (ModuleCat.{u} Λ) ⋙ etaleToNisnevichPullback Y (ModuleCat.{u} Λ) ≅
      etaleToNisnevichPullback X (ModuleCat.{u} Λ) ⋙ f.smallEtalePullback (ModuleCat.{u} Λ) :=
  etaleToNisnevichPullbackBaseChangeIso f (ModuleCat.{u} Λ)

/-! ### Base change for the comparison `X_Nis → X_Zar` -/

namespace Hom

/-- For `f : Y ⟶ X`, base change of the open subschemes of `X`, as étale `X`-schemes, along `f` is
their preimage under `f`: `U ×_X Y ≅ f⁻¹ U` as étale `Y`-schemes, naturally in `U`. -/
noncomputable def opensToEtaleCompSmallEtaleBaseChangeIso :
    opensToEtale X ⋙ f.smallEtaleBaseChange ≅ Opens.map f.base ⋙ opensToEtale Y :=
  NatIso.ofComponents
    (fun U ↦ MorphismProperty.Over.isoMk
      (pullbackSymmetry U.ι f ≪≫ pullbackRestrictIsoRestrict f U)
      (by
        -- The goal, stated with objects of `Y.Etale`, is not type-correct at instance
        -- transparency, so `rw` and `simp` cannot rewrite it. `change` restates it with the
        -- underlying schemes, to which the objects of `Y.Etale` unfold.
        change (pullbackSymmetry U.ι f).hom ≫ (pullbackRestrictIsoRestrict f U).hom ≫
          (f ⁻¹ᵁ U).ι = pullback.snd U.ι f
        rw [pullbackRestrictIsoRestrict_hom_ι, pullbackSymmetry_hom_comp_fst]))
    -- Morphisms to an open subscheme of `Y` over `Y` are unique.
    fun _ ↦ (subsingleton_hom_opensToEtale_obj Y _ _).elim _ _

/-- On underlying schemes, `opensToEtaleCompSmallEtaleBaseChangeIso f` at `U` is
`U ×_X Y ≅ Y ×_X U ≅ f⁻¹ U`. -/
@[simp]
theorem opensToEtaleCompSmallEtaleBaseChangeIso_hom_app_left (U : X.Opens) :
    ((f.opensToEtaleCompSmallEtaleBaseChangeIso).hom.app U).left =
      (pullbackSymmetry U.ι f).hom ≫ (pullbackRestrictIsoRestrict f U).hom :=
  (rfl)

/-- On underlying schemes, the inverse of `opensToEtaleCompSmallEtaleBaseChangeIso f` at `U` is
`f⁻¹ U ≅ Y ×_X U ≅ U ×_X Y`. -/
@[simp]
theorem opensToEtaleCompSmallEtaleBaseChangeIso_inv_app_left (U : X.Opens) :
    ((f.opensToEtaleCompSmallEtaleBaseChangeIso).inv.app U).left =
      (pullbackRestrictIsoRestrict f U).inv ≫ (pullbackSymmetry U.ι f).inv :=
  (rfl)

end Hom

/-- **`X_Nis → X_Zar` commutes with base change, direct images.** For `f : Y ⟶ X`, restricting
the Nisnevich direct image of a Nisnevich sheaf on `Y` to the open subschemes of `X` is the
Zariski direct image of its restriction to the open subschemes of `Y`. The first is restriction
along `U ↦ U ×_X Y` and the second along `U ↦ f⁻¹ U`, which agree up to
`Hom.opensToEtaleCompSmallEtaleBaseChangeIso`. -/
noncomputable def nisnevichToZariskiPushforwardBaseChangeIso :
    f.smallNisnevichPushforward A ⋙ nisnevichToZariskiPushforward X A ≅
      nisnevichToZariskiPushforward Y A ⋙ (Opens.map f.base).sheafPushforwardContinuous A
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y) :=
  letI := Functor.isContinuous_comp (Opens.map f.base) (opensToEtale Y)
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y) (smallNisnevichTopology Y)
  Functor.sheafPushforwardContinuousComp' f.opensToEtaleCompSmallEtaleBaseChangeIso A
      (Opens.grothendieckTopology X) (smallNisnevichTopology X) (smallNisnevichTopology Y) ≪≫
    (Functor.sheafPushforwardContinuousComp _ _ _ _ _ _).symm

/-- On sections over an open `U` of `X`, `nisnevichToZariskiPushforwardBaseChangeIso` is the
restriction along the inverse of `Hom.opensToEtaleCompSmallEtaleBaseChangeIso`, from
`U ×_X Y` to `f⁻¹ U`. -/
@[simp]
theorem nisnevichToZariskiPushforwardBaseChangeIso_hom_app_hom_app
    (F : Sheaf (smallNisnevichTopology Y) A) (U : X.Opensᵒᵖ) :
    ((nisnevichToZariskiPushforwardBaseChangeIso f A).hom.app F).hom.app U =
      F.obj.map (f.opensToEtaleCompSmallEtaleBaseChangeIso.inv.app U.unop).op := by
  -- `simp` reaches `F.obj.map _ ≫ 𝟙 _`, but cannot rewrite the object inside the identity, which
  -- agrees with the expected one only up to unfolding, so `Category.comp_id` closes the goal.
  simp only [Functor.comp_obj, nisnevichToZariskiPushforwardBaseChangeIso, Iso.trans_hom,
    Iso.symm_hom, NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom,
    Functor.sheafPushforwardContinuousComp'_hom_app_hom_app,
    Functor.sheafPushforwardContinuousComp_inv_app_hom_app]
  exact Category.comp_id _

/-- On sections over an open `U` of `X`, the inverse of
`nisnevichToZariskiPushforwardBaseChangeIso` is the restriction along
`Hom.opensToEtaleCompSmallEtaleBaseChangeIso`, from `f⁻¹ U` to `U ×_X Y`. -/
@[simp]
theorem nisnevichToZariskiPushforwardBaseChangeIso_inv_app_hom_app
    (F : Sheaf (smallNisnevichTopology Y) A) (U : X.Opensᵒᵖ) :
    ((nisnevichToZariskiPushforwardBaseChangeIso f A).inv.app F).hom.app U =
      F.obj.map (f.opensToEtaleCompSmallEtaleBaseChangeIso.hom.app U.unop).op := by
  -- As in `nisnevichToZariskiPushforwardBaseChangeIso_hom_app_hom_app`, with the identity on the
  -- left.
  simp only [Functor.comp_obj, nisnevichToZariskiPushforwardBaseChangeIso, Iso.trans_inv,
    Iso.symm_inv, NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom,
    Functor.sheafPushforwardContinuousComp_hom_app_hom_app,
    Functor.sheafPushforwardContinuousComp'_inv_app_hom_app]
  exact Category.id_comp _

section NisnevichToZariskiPullback

variable [HasWeakSheafify (smallNisnevichTopology X) A]
  [HasWeakSheafify (smallNisnevichTopology Y) A]
  [(f.smallNisnevichPushforward A).IsRightAdjoint]
  [((Opens.map f.base).sheafPushforwardContinuous A (Opens.grothendieckTopology X)
    (Opens.grothendieckTopology Y)).IsRightAdjoint]

/-- **`X_Nis → X_Zar` commutes with base change, inverse images.** For `f : Y ⟶ X`, the Zariski
inverse image along `f` followed by the inverse image of `Y_Nis → Y_Zar` is the inverse image of
`X_Nis → X_Zar` followed by the Nisnevich inverse image along `f`: the left adjoints of the two
composites in `nisnevichToZariskiPushforwardBaseChangeIso` agree. -/
noncomputable def nisnevichToZariskiPullbackBaseChangeIso :
    (Opens.map f.base).sheafPullback A (Opens.grothendieckTopology X)
        (Opens.grothendieckTopology Y) ⋙ nisnevichToZariskiPullback Y A ≅
      nisnevichToZariskiPullback X A ⋙ f.smallNisnevichPullback A :=
  (((Opens.map f.base).sheafAdjunctionContinuous A (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology Y)).comp (nisnevichToZariskiAdjunction Y A)).leftAdjointUniq
    (((nisnevichToZariskiAdjunction X A).comp (f.smallNisnevichAdjunction A)).ofNatIsoRight
      (nisnevichToZariskiPushforwardBaseChangeIso f A))

/-- `nisnevichToZariskiPullbackBaseChangeIso` is characterized by the units of the two composite
adjunctions: it carries the unit through the Zariski site of `Y` to the unit through the small
Nisnevich site of `X`, followed by `nisnevichToZariskiPushforwardBaseChangeIso`. -/
@[reassoc]
theorem unit_nisnevichToZariskiPullbackBaseChangeIso_hom :
    (((Opens.map f.base).sheafAdjunctionContinuous A (Opens.grothendieckTopology X)
          (Opens.grothendieckTopology Y)).comp (nisnevichToZariskiAdjunction Y A)).unit ≫
        Functor.whiskerRight (nisnevichToZariskiPullbackBaseChangeIso f A).hom
          (nisnevichToZariskiPushforward Y A ⋙ (Opens.map f.base).sheafPushforwardContinuous A
            (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)) =
      ((nisnevichToZariskiAdjunction X A).comp (f.smallNisnevichAdjunction A)).unit ≫
        Functor.whiskerLeft (nisnevichToZariskiPullback X A ⋙ f.smallNisnevichPullback A)
          (nisnevichToZariskiPushforwardBaseChangeIso f A).hom := by
  rw [nisnevichToZariskiPullbackBaseChangeIso, Adjunction.unit_leftAdjointUniq_hom]
  simp [Adjunction.ofNatIsoRight]

end NisnevichToZariskiPullback

end AlgebraicGeometry.Scheme

