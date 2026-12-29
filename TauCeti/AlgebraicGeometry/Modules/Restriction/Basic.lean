/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

import TauCeti.CategoryTheory.Functor.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExtensionByZero
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.Unit
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Restriction of module sheaves preserves limits, injectives, and free modules

Restriction along an open immersion has a left adjoint, given by sheafifying the corresponding
presheaf pullback along the functor taking an open to its image. It therefore preserves limits,
in addition to preserving colimits by Mathlib's restriction--pushforward adjunction. In
particular, ambient kernels can be computed after restriction to an open subscheme. Pullback
along an open immersion also preserves limits, since it is naturally isomorphic to restriction.

Restriction preserves injective module sheaves because its left adjoint, extension by zero,
is exact. Thus injective resolutions may be restricted to an open subscheme without losing
injectivity of their terms. Being a left adjoint that preserves the structure sheaf, restriction
also sends free module sheaves to free module sheaves on the same generators.

A module sheaf is zero exactly when its restrictions to the members of an open cover are zero
(`AlgebraicGeometry.Scheme.Modules.isZero_iff_of_iSup_eq_top`), and two morphisms of module sheaves
agree when their restrictions to the members of an open cover agree
(`AlgebraicGeometry.Scheme.Modules.hom_ext_of_iSup_eq_top`), both by the sheaf condition.
Global sections of the restriction to an open `U` are sections over `U`
(`AlgebraicGeometry.Scheme.Modules.restrictAppTopIso`), naturally in the module.
Restriction along an open immersion factors through restriction to its open image
(`AlgebraicGeometry.Scheme.Modules.restrictFunctorOpensRangeIso`). Equivalently, restriction
to the open image is the composite of pullback along the immersion and its image isomorphism
(`AlgebraicGeometry.Scheme.Modules.restrictFunctorOpensRangeIsoPullback`). The equivalence from the
slice site to the open subscheme preserves free modules on the same generators
(`overEquivFunctorObjFreeIso`). Trivializations pass between the slice site and the open subscheme
via `restrictIsoFreeOfOverIsoFree` and `overIsoFreeOfRestrictIsoFree`.
Restriction to an open `U` only sees sections over opens contained in `U`: a morphism that is an
isomorphism on those sections restricts to an isomorphism
(`AlgebraicGeometry.Scheme.Modules.isIso_restrictFunctor_map_of_isIso_app`), and over them the
unit of the restriction--pushforward adjunction is an isomorphism on sections
(`AlgebraicGeometry.Scheme.Modules.isIso_restrictAdjunction_unit_app_app`), so the unit is an
isomorphism along an open immersion with full image
(`AlgebraicGeometry.Scheme.Modules.isIso_restrictAdjunction_unit_app_of_opensRange_eq_top`);
along an open immersion from an empty scheme the unit is zero
(`AlgebraicGeometry.Scheme.Modules.restrictAdjunction_unit_app_eq_zero_of_isEmpty`), and a
morphism is killed by the unit exactly when its restriction vanishes
(`AlgebraicGeometry.Scheme.Modules.comp_restrictAdjunction_unit_app_eq_zero_iff`). For a finite
open cover the units embed a module into the direct sum of the direct images of its restrictions
(`AlgebraicGeometry.Scheme.Modules.mono_biproduct_lift_restrictAdjunction_unit`). Restriction
along an isomorphism of schemes reflects isomorphisms, a morphism that is an isomorphism over an
open is one over every smaller open and, along an open immersion, exactly when it is one over the
image, and a submodule containing one that is everything over an open is everything over it.

The adjunction is Mathlib's `SheafOfModules.PullbackConstruction.adjunction`; the underlying
presheaf right adjoint is supplied by `TauCeti.SheafOfModules.isRightAdjoint_pushforward_hom`.
Restriction is the pushforward along the isomorphism of structure sheaves
`AlgebraicGeometry.Scheme.Modules.restrictRingCatSheafHom`, given on sections by the inverses of
`Scheme.Hom.appIso`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

section RingCatSheafHom

variable {U Y : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j]

/-- The morphism of sheaves of rings along `j.opensFunctor`, given on sections by the inverses of
the isomorphisms `Scheme.Hom.appIso`, along which `Scheme.Modules.restrictFunctor j` is the
pushforward of sheaves of modules. -/
-- Exposed because exported statements, such as the instance `restrictFunctorLaxMonoidal` and the
-- section lemmas of `Scheme.PresheafOfModules.restrictFunctor`, are checked by unfolding
-- restriction to the pushforward along this morphism.
@[expose]
noncomputable def restrictRingCatSheafHom :
    U.ringCatSheaf ⟶ (j.opensFunctor.sheafPushforwardContinuous _ _ _).obj Y.ringCatSheaf :=
  letI α : U.presheaf ⟶ j.opensFunctor.op ⋙ Y.presheaf := { app W := (j.appIso W.unop).inv }
  ⟨Functor.whiskerRight α (forget₂ CommRingCat RingCat)⟩

/-- The coefficient map for restriction along an open immersion is an isomorphism: on
each open it is the inverse of the structure-sheaf isomorphism. -/
instance isIso_restrictRingCatSheafHom : IsIso (restrictRingCatSheafHom j) := by
  have : IsIso ((TopCat.Sheaf.forget RingCat U).map (restrictRingCatSheafHom j)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro W
    exact inferInstanceAs (IsIso ((forget₂ CommRingCat RingCat).map (j.appIso W.unop).inv))
  exact isIso_of_reflects_iso (restrictRingCatSheafHom j) (TopCat.Sheaf.forget RingCat U)

end RingCatSheafHom

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

open Opposite

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- The section isomorphism for an open inclusion respects the base-ring actions. -/
theorem restrictAppIso_hom_smul_baseRing (M : X.Modules) (V : X.Opens)
    (A : V.toScheme.Opens) (r : R) (x : Γ(M.restrict V.ι, A)) :
    letI : V.toScheme.Over (Spec (.of R)) := ⟨V.ι ≫ (X ↘ Spec (.of R))⟩
    (M.restrictAppIso V.ι A).hom
      ((V.toScheme.baseRingToStructurePresheaf R).app (op A) r • x) =
      (X.baseRingToStructurePresheaf R).app (op (V.ι ''ᵁ A)) r •
        (M.restrictAppIso V.ι A).hom x := by
  let : V.toScheme.Over (Spec (.of R)) := ⟨V.ι ≫ (X ↘ Spec (.of R))⟩
  have : V.ι.IsOver (Spec (.of R)) := ⟨rfl⟩
  -- Unfold the restricted section module to match the action by its section ring.
  erw [M.smul_restrictAppIso_hom_apply V.ι A]
  refine congrArg (fun a : Γ(X, V.ι ''ᵁ A) ↦ a • (M.restrictAppIso V.ι A).hom x) ?_
  rw [← Scheme.baseRingToStructurePresheaf_app_comp_appLE_of_isOver_apply R V.ι
    (V.ι.preimage_image_eq A).ge, ← V.ι.appIso_hom' A, Iso.hom_inv_id_apply]

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti

/-- Restriction of module sheaves along an open immersion is a right adjoint, so it preserves
limits. Its left adjoint is the sheafified presheaf pullback along the open-image functor. -/
noncomputable instance _root_.AlgebraicGeometry.Scheme.Modules.restrictFunctorIsRightAdjoint
    {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsOpenImmersion f] :
    (AlgebraicGeometry.Scheme.Modules.restrictFunctor f).IsRightAdjoint :=
  inferInstanceAs
    (SheafOfModules.pushforward
      (AlgebraicGeometry.Scheme.Modules.restrictRingCatSheafHom f)).IsRightAdjoint

/-- Restriction along an open immersion is additive. In particular it preserves the zero
morphisms used in kernel diagrams. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.restrictFunctorAdditive
    {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsOpenImmersion f] :
    (AlgebraicGeometry.Scheme.Modules.restrictFunctor f).Additive :=
  (AlgebraicGeometry.Scheme.Modules.restrictFunctor f).additive_of_preserves_binary_products

end TauCeti

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory Limits

/-- The forward restriction isomorphism leaves the underlying section unchanged. -/
lemma restrictAppIso_hom_apply {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (M : Y.Modules) (U : X.Opens) (s : Γ(M.restrict f, U)) :
    (M.restrictAppIso f U).hom s = s := rfl

/-- The inverse restriction isomorphism leaves the underlying section unchanged. -/
lemma restrictAppIso_inv_apply {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (M : Y.Modules) (U : X.Opens) (s : Γ(M, f ''ᵁ U)) :
    (M.restrictAppIso f U).inv s = s := rfl

/-- On sections, restriction of the structure sheaf is identified with the structure sheaf
by the ring isomorphism of an open immersion. -/
lemma restrictUnitIso_hom_app {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (U : X.Opens)
    (s : Γ((show Y.Modules from SheafOfModules.unit Y.ringCatSheaf).restrict f, U)) :
    (restrictUnitIso f).hom.app U s =
      (f.appIso U).hom
        (((show Y.Modules from SheafOfModules.unit Y.ringCatSheaf).restrictAppIso f U).hom s) :=
  rfl

/-- Restriction acts on the sections over `U` of a morphism `φ` as `φ` on the sections over the
image `f ''ᵁ U`, under the identifications `Scheme.Modules.restrictAppIso`. -/
@[reassoc (attr := simp)]
lemma restrictFunctor_map_app_restrictAppIso_hom {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] {M N : Y.Modules} (φ : M ⟶ N) (U : X.Opens) :
    ((restrictFunctor f).map φ).app U ≫ (N.restrictAppIso f U).hom =
      (M.restrictAppIso f U).hom ≫ φ.app (f ''ᵁ U) :=
  rfl

/-- The global sections of the restriction of `M` to an open `U` are the sections of `M` over `U`:
the identification `Scheme.Modules.restrictAppIso` over `⊤`, followed by the equality
`Scheme.Opens.ι_image_top` of `U.ι ''ᵁ ⊤` and `U`. -/
noncomputable def restrictAppTopIso {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) :
    Γ(M.restrict U.ι, ⊤) ≅ Γ(M, U) :=
  M.restrictAppIso U.ι ⊤ ≪≫ M.presheaf.mapIso (eqToIso U.ι_image_top.symm).op

/-- `restrictAppTopIso` is `restrictAppIso` over `⊤` followed by the restriction map of `M` along
the equality `U = U.ι ''ᵁ ⊤`. -/
lemma restrictAppTopIso_hom {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) :
    (M.restrictAppTopIso U).hom =
      (M.restrictAppIso U.ι ⊤).hom ≫ M.presheaf.map (eqToHom U.ι_image_top.symm).op :=
  (rfl)

/-- The inverse of `restrictAppTopIso` is the restriction map of `M` along the equality
`U.ι ''ᵁ ⊤ = U` followed by the inverse of `restrictAppIso` over `⊤`. -/
lemma restrictAppTopIso_inv {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) :
    (M.restrictAppTopIso U).inv =
      M.presheaf.map (eqToHom U.ι_image_top).op ≫ (M.restrictAppIso U.ι ⊤).inv :=
  (rfl)

/-- The restriction of a morphism `φ` to an open `U` acts on global sections as `φ` acts on
sections over `U`, under the identifications `Scheme.Modules.restrictAppTopIso`. -/
@[reassoc (attr := simp)]
lemma restrictFunctor_map_app_restrictAppTopIso_hom {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (U : X.Opens) :
    ((restrictFunctor U.ι).map φ).app ⊤ ≫ (N.restrictAppTopIso U).hom =
      (M.restrictAppTopIso U).hom ≫ φ.app U := by
  rw [restrictAppTopIso_hom, restrictAppTopIso_hom,
    restrictFunctor_map_app_restrictAppIso_hom_assoc, Category.assoc]
  exact congrArg _ (φ.mapPresheaf.naturality _).symm

/-- Restriction of a map out of the structure sheaf corresponds to restriction of its
section under the canonical identifications over an open subscheme. -/
theorem restrictAppTopIso_hom_unitHomEquivTop {X : Scheme.{u}} {N : X.Modules}
    (f : unit X ⟶ N) (U : X.Opens) :
    (N.restrictAppTopIso U).hom ((N.restrict U.ι).unitHomEquivTop
      ((restrictUnitIso U.ι).inv ≫ (restrictFunctor U.ι).map f)) =
      N.presheaf.map U.leTop.op (N.unitHomEquivTop f) := by
  have h := SheafOfModules.pushforwardSections_unitHomEquiv (F := U.ι.opensFunctor)
    (restrictRingCatSheafHom U.ι) f
  -- The unit equivalences use SheafOfModules, while f lives in X.Modules.
  erw [unitHomEquivTop_eq_sectionsEquivTop, unitHomEquivTop_eq_sectionsEquivTop]
  -- Restriction is pushforward along the image functor, with unit map (restrictUnitIso U.ι).inv.
  refine (congrArg (fun s ↦ (N.restrictAppTopIso U).hom
    ((N.restrict U.ι).sectionsEquivTop s)) h.symm).trans ?_
  erw [restrictAppTopIso_hom, ConcreteCategory.comp_apply, sectionsEquivTop_apply,
    sectionsEquivTop_apply]
  exact (PresheafOfModules.sections_property (N.unitHomEquiv f)
    (eqToHom U.ι_image_top.symm).op).trans
    (PresheafOfModules.sections_property (N.unitHomEquiv f) U.leTop.op).symm

/-- Restricting along `e.inv` and then along `e.hom` is naturally isomorphic to the identity
of `X.Modules`. -/
noncomputable def restrictFunctorInvCompHomIso {X Y : Scheme.{u}} (e : X ≅ Y) :
    restrictFunctor e.inv ⋙ restrictFunctor e.hom ≅ 𝟭 X.Modules :=
  (restrictFunctorComp e.hom e.inv).symm ≪≫
    restrictFunctorCongr e.hom_inv_id ≪≫ restrictFunctorId

-- Explicit open equalities fix the section types before unfolding restriction. In both proofs,
-- `erw` identifies restricted-section wrappers with the corresponding sections of `M`.
@[simp]
lemma restrictFunctorInvCompHomIso_hom_app_app {X Y : Scheme.{u}} (e : X ≅ Y)
    (M : X.Modules) (U : X.Opens) :
    ((restrictFunctorInvCompHomIso e).hom.app M).app U =
      M.presheaf.map (eqToHom (show U = e.inv ''ᵁ (e.hom ''ᵁ U) by simp)).op := by
  simp only [Functor.comp_obj, Functor.id_obj, restrictFunctorInvCompHomIso, Iso.trans_hom,
    Iso.symm_hom, NatTrans.comp_app, Hom.comp_app, restrictFunctorComp_inv_app_app,
    Functor.op_obj, eqToHom_op, restrictFunctorCongr_hom_app_app, restrictFunctorId_hom_app_app]
  erw [← Functor.map_comp, ← Functor.map_comp]
  rfl

@[simp]
lemma restrictFunctorInvCompHomIso_inv_app_app {X Y : Scheme.{u}} (e : X ≅ Y)
    (M : X.Modules) (U : X.Opens) :
    ((restrictFunctorInvCompHomIso e).inv.app M).app U =
      M.presheaf.map (eqToHom (show e.inv ''ᵁ (e.hom ''ᵁ U) = U by simp)).op := by
  simp only [Functor.id_obj, Functor.comp_obj, restrictFunctorInvCompHomIso, Iso.trans_inv,
    Iso.symm_inv, Category.assoc, NatTrans.comp_app, Hom.comp_app,
    restrictFunctorId_inv_app_app, eqToHom_op, restrictFunctorCongr_inv_app_app,
    restrictFunctorComp_hom_app_app, Functor.op_obj]
  erw [← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- Restriction along an isomorphism of schemes `e : X ≅ Y` is an equivalence
`Y.Modules ≌ X.Modules`, with inverse the restriction along `e.inv` and with unit and counit
given by `Scheme.Modules.restrictFunctorInvCompHomIso`. -/
noncomputable def restrictEquivalence {X Y : Scheme.{u}} (e : X ≅ Y) : Y.Modules ≌ X.Modules :=
  CategoryTheory.Equivalence.mk (restrictFunctor e.hom) (restrictFunctor e.inv)
    (restrictFunctorInvCompHomIso e.symm).symm (restrictFunctorInvCompHomIso e)

/-- The functor of `restrictEquivalence e` is the restriction along `e.hom`. -/
@[simp]
lemma restrictEquivalence_functor {X Y : Scheme.{u}} (e : X ≅ Y) :
    (restrictEquivalence e).functor = restrictFunctor e.hom :=
  (rfl)

/-- The inverse of `restrictEquivalence e` is the restriction along `e.inv`. -/
@[simp]
lemma restrictEquivalence_inverse {X Y : Scheme.{u}} (e : X ≅ Y) :
    (restrictEquivalence e).inverse = restrictFunctor e.inv :=
  (rfl)

/-- Restriction along an open immersion `f` is restriction to its open image followed by
restriction along the isomorphism of the source with the image. -/
noncomputable def restrictFunctorOpensRangeIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] :
    restrictFunctor f.opensRange.ι ⋙ restrictFunctor f.isoOpensRange.hom ≅ restrictFunctor f :=
  (restrictFunctorComp f.isoOpensRange.hom f.opensRange.ι).symm ≪≫
    restrictFunctorCongr f.isoOpensRange_hom_ι

@[simp]
lemma restrictFunctorOpensRangeIso_hom_app_app {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (M : Y.Modules) (U : X.Opens) :
    ((restrictFunctorOpensRangeIso f).hom.app M).app U =
      M.presheaf.map (eqToHom (show f ''ᵁ U = f.opensRange.ι ''ᵁ (f.isoOpensRange.hom ''ᵁ U) by
        simp [← Scheme.Hom.comp_image])).op := by
  simp only [restrictFunctorOpensRangeIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Hom.comp_app, restrictFunctorComp_inv_app_app, restrictFunctorCongr_hom_app_app]
  exact (M.presheaf.map_comp _ _).symm

@[simp]
lemma restrictFunctorOpensRangeIso_inv_app_app {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (M : Y.Modules) (U : X.Opens) :
    ((restrictFunctorOpensRangeIso f).inv.app M).app U =
      M.presheaf.map (eqToHom (show f.opensRange.ι ''ᵁ (f.isoOpensRange.hom ''ᵁ U) = f ''ᵁ U by
        simp [← Scheme.Hom.comp_image])).op := by
  simp only [restrictFunctorOpensRangeIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Hom.comp_app, restrictFunctorComp_hom_app_app, restrictFunctorCongr_inv_app_app]
  exact (M.presheaf.map_comp _ _).symm

section OpenImage

variable {X Y : Scheme.{u}}

/-- Restriction to the open image agrees naturally with pullback via the image isomorphism. -/
noncomputable def restrictFunctorOpensRangeIsoPullback (f : X ⟶ Y) [IsOpenImmersion f] :
    restrictFunctor f.opensRange.ι ≅ pullback f ⋙ pullback f.isoOpensRange.inv :=
  restrictFunctorIsoPullback f.opensRange.ι ≪≫
    (pullbackCongr f.isoOpensRange_inv_comp).symm ≪≫
    (pullbackComp f.isoOpensRange.inv f).symm

/-- The forward comparison along an open immersion is the composite of the
restriction and pullback comparison maps. -/
@[simp]
theorem restrictFunctorOpensRangeIsoPullback_hom_app (f : X ⟶ Y) [IsOpenImmersion f]
    (M : Y.Modules) : (restrictFunctorOpensRangeIsoPullback f).hom.app M =
      (restrictFunctorIsoPullback f.opensRange.ι).hom.app M ≫
        (pullbackCongr f.isoOpensRange_inv_comp).inv.app M ≫
        (pullbackComp f.isoOpensRange.inv f).inv.app M := by
  simp only [restrictFunctorOpensRangeIsoPullback, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app]

/-- The inverse comparison along an open immersion is the composite of the
inverse pullback and restriction comparison maps. -/
@[simp]
theorem restrictFunctorOpensRangeIsoPullback_inv_app (f : X ⟶ Y) [IsOpenImmersion f]
    (M : Y.Modules) : (restrictFunctorOpensRangeIsoPullback f).inv.app M =
      (pullbackComp f.isoOpensRange.inv f).hom.app M ≫
        (pullbackCongr f.isoOpensRange_inv_comp).hom.app M ≫
        (restrictFunctorIsoPullback f.opensRange.ι).inv.app M := by
  simp only [restrictFunctorOpensRangeIsoPullback, Iso.trans_inv, Iso.symm_inv,
    NatTrans.comp_app, Category.assoc]

end OpenImage

/-- Restriction to an open subscheme preserves injective module sheaves. In particular,
restricting the terms of an injective resolution gives injective terms. -/
private instance restrictFunctorPreservesInjectiveObjectsInclusion {X : Scheme.{u}} (U : X.Opens) :
    (restrictFunctor U.ι).PreservesInjectiveObjects where
  injective_obj {M} hM := by
    exact Injective.of_iso ((overFunctorEquiv U).app M)
      ((overEquiv U).functor.injective_obj_of_injective
        ((SheafOfModules.overFunctor X.ringCatSheaf U).injective_obj_of_injective hM))

/-- Restriction along any open immersion preserves injective module sheaves. -/
instance (priority := low) restrictFunctorPreservesInjectiveObjects {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsOpenImmersion f] :
    (restrictFunctor f).PreservesInjectiveObjects where
  injective_obj {M} hM := by
    -- Factor through the open image. Restriction along the intervening isomorphism
    -- is an equivalence, with comparison isomorphisms supplied by functoriality.
    let e := f.isoOpensRange
    have : (restrictFunctor e.hom).PreservesInjectiveObjects :=
      inferInstanceAs (restrictEquivalence e).functor.PreservesInjectiveObjects
    exact Injective.of_iso ((restrictFunctorOpensRangeIso f).app M)
      ((restrictFunctor e.hom).injective_obj_of_injective
        ((restrictFunctor f.opensRange.ι).injective_obj_of_injective hM))

/-- Pullback along an open immersion preserves limits, since it is restriction. -/
noncomputable instance
    _root_.AlgebraicGeometry.Scheme.Hom.preservesLimits_pullback_of_isOpenImmersion
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    PreservesLimits (pullback f) :=
  preservesLimits_of_natIso (restrictFunctorIsoPullback f)

/-- Module pullback along an open immersion preserves injective modules, since restriction does. -/
instance injective_pullback_obj_of_isOpenImmersion {X Y : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] (I : X.Modules) [Injective I] :
    Injective ((pullback f).obj I) :=
  Injective.of_iso ((restrictFunctorIsoPullback f).app I) inferInstance

/-- Restriction along an open immersion sends the free module on `ι` to the free module on `ι`. -/
noncomputable def restrictFreeIso {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    (ι : Type u) :
    restrict (SheafOfModules.free (R := X.ringCatSheaf) ι) f ≅
      SheafOfModules.free (R := Y.ringCatSheaf) ι :=
  -- The functor is rebound with its type as a functor between categories of sheaves of modules,
  -- where `SheafOfModules.mapFreeIso` seeks its colimit-preservation instance.
  let G : SheafOfModules X.ringCatSheaf ⥤ SheafOfModules Y.ringCatSheaf := restrictFunctor f
  have : PreservesColimitsOfShape (Discrete ι) G :=
    (restrictAdjunction f).leftAdjoint_preservesColimits.preservesColimitsOfShape
  (SheafOfModules.mapFreeIso G ι (restrictUnitIso f).symm).symm

section FreeTrivialization

variable {X : Scheme.{u}}

/-- The identification of modules on the slice site over an open `U` with modules on the open
subscheme `U` preserves free modules. -/
noncomputable def overEquivFunctorObjFreeIso (U : X.Opens) (I : Type u) :
    (overEquiv U).functor.obj (SheafOfModules.free I) ≅ SheafOfModules.free I :=
  -- The functor is rebound with its type as a functor between categories of sheaves of modules,
  -- where `SheafOfModules.mapFreeIso` seeks its colimit-preservation instance.
  let F : SheafOfModules (X.ringCatSheaf.over U) ⥤ SheafOfModules (U : Scheme).ringCatSheaf :=
    (overEquiv U).functor
  have : PreservesColimitsOfShape (Discrete I) F :=
    (overEquiv U).toAdjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape
  (SheafOfModules.mapFreeIso F I (U.sheafOfModulesEquivOverUnit X.ringCatSheaf).symm).symm

/-- A trivialization of `M` on the slice site over an open `U` gives a trivialization of the
restriction of `M` to the open subscheme `U`. -/
noncomputable def restrictIsoFreeOfOverIsoFree (M : X.Modules) (U : X.Opens) {I : Type u}
    (e : M.over U ≅ SheafOfModules.free I) : M.restrict U.ι ≅ SheafOfModules.free I :=
  ((overFunctorEquiv U).app M).symm ≪≫ (overEquiv U).functor.mapIso e ≪≫
    overEquivFunctorObjFreeIso U I

/-- A trivialization of the restriction of `M` to the open subscheme `U` gives a trivialization
of `M` on the slice site over `U`. -/
noncomputable def overIsoFreeOfRestrictIsoFree (M : X.Modules) (U : X.Opens) {I : Type u}
    (e : M.restrict U.ι ≅ SheafOfModules.free I) : M.over U ≅ SheafOfModules.free I :=
  (overEquiv U).fullyFaithfulFunctor.preimageIso ((overFunctorEquiv U).app M ≪≫ e ≪≫
    (overEquivFunctorObjFreeIso U I).symm)

end FreeTrivialization

/-- The restriction to an open is zero if and only if every smaller open has trivial
sections. -/
theorem isZero_restrict_iff {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) :
    IsZero (M.restrict U.ι) ↔ ∀ V : X.Opens, V ≤ U → Subsingleton Γ(M, V) := by
  rw [isZero_iff_subsingleton_sections]
  constructor
  · intro h V hV
    let W := U.ι ⁻¹ᵁ V
    have e : U.ι ''ᵁ W = V := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.2 hV]
    rw [← e]
    have := h W
    exact (M.restrictAppIso U.ι W).symm.addCommGroupIsoToAddEquiv.injective.subsingleton
  · intro h W
    have := h (U.ι ''ᵁ W) ((U.ι.image_le_opensRange W).trans (by simp))
    exact (M.restrictAppIso U.ι W).addCommGroupIsoToAddEquiv.injective.subsingleton

/-- A sheaf of modules on a scheme is zero exactly when its restrictions to the members of an open
cover are zero. -/
theorem isZero_iff_of_iSup_eq_top {X : Scheme.{u}} {ι : Type*} (U : ι → X.Opens)
    (hU : iSup U = ⊤) (M : X.Modules) :
    IsZero M ↔ ∀ i, IsZero (M.restrict (U i).ι) := by
  refine ⟨fun h i ↦ (restrictFunctor (U i).ι).map_isZero h, fun h ↦ ?_⟩
  rw [IsZero.iff_id_eq_zero]
  refine hom_ext _ _ fun V ↦ ?_
  ext s
  simp only [Hom.id_app, Hom.zero_app, AddCommGrpCat.hom_id, AddCommGrpCat.hom_zero,
    AddMonoidHom.id_apply, zero_apply]
  -- `s` vanishes on each `V ⊓ U i`, the image of the preimage of `V` in `U i`
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    (fun i ↦ (U i).ι ''ᵁ ((U i).ι ⁻¹ᵁ V)) V (fun i ↦ homOfLE ((U i).ι.image_preimage_le V))
    ?_ s 0 fun i ↦ ?_
  · simp_rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      ← iSup_inf_eq, hU, top_inf_eq, le_rfl]
  · rw [map_zero]
    exact ((isZero_restrict_iff M (U i)).mp (h i) _ ((U i).ι_image_le _)).elim _ _

/-- Equal pullbacks remain equal after restriction to an open in a commuting square. -/
theorem restrictFunctor_map_eq_of_pullback_map_eq {V W U X : Scheme.{u}}
    {j : U ⟶ X} {b : W ⟶ X} {a : V ⟶ U} {k : V ⟶ W} [IsOpenImmersion b]
    (sq : k ≫ b = a ≫ j) {M N : X.Modules} {φ₁ φ₂ : M ⟶ N}
    (h : (pullback j).map φ₁ = (pullback j).map φ₂) :
    (pullback k).map ((restrictFunctor b).map φ₁) =
      (pullback k).map ((restrictFunctor b).map φ₂) := by
  have e := Functor.isoWhiskerRight (restrictFunctorIsoPullback b) (pullback k) ≪≫
    pullbackComp k b ≪≫ pullbackCongr sq ≪≫ (pullbackComp a j).symm
  exact (Functor.map_eq_map_iff_of_iso e).mpr (congrArg (pullback a).map h)

/-- Two morphisms of sheaves of modules on a scheme agree when their restrictions to the members
of an open cover agree. -/
theorem hom_ext_of_iSup_eq_top {X : Scheme.{u}} {ι : Type*} (U : ι → X.Opens)
    (hU : iSup U = ⊤) {M N : X.Modules} {φ ψ : M ⟶ N}
    (h : ∀ i, (restrictFunctor (U i).ι).map φ = (restrictFunctor (U i).ι).map ψ) : φ = ψ := by
  refine hom_ext _ _ fun V ↦ ?_
  ext s
  -- `φ s` and `ψ s` agree on each `V ⊓ U i`, the image of the preimage of `V` in `U i`
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    (fun i ↦ (U i).ι ''ᵁ ((U i).ι ⁻¹ᵁ V)) V (fun i ↦ homOfLE ((U i).ι.image_preimage_le V))
    ?_ _ _ fun i ↦ ?_
  · simp_rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      ← iSup_inf_eq, hU, top_inf_eq, le_rfl]
  · have hφ := φ.mapPresheaf.naturality_apply (homOfLE ((U i).ι.image_preimage_le V)).op s
    have hψ := ψ.mapPresheaf.naturality_apply (homOfLE ((U i).ι.image_preimage_le V)).op s
    simp only [mapPresheaf_app] at hφ hψ
    refine hφ.symm.trans (Eq.trans ?_ hψ)
    -- Restriction along `(U i).ι` is a pushforward: its components over an open `W` of `U i` are
    -- the components over the image of `W`, so `h i` compares `φ` and `ψ` over that image.
    exact congr(($(h i)).app ((U i).ι ⁻¹ᵁ V) _)

/-- A morphism of `𝒪_X`-modules restricts to an isomorphism over an open `U` if it is an
isomorphism on sections over every open contained in `U`. -/
theorem isIso_restrictFunctor_map_of_isIso_app {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (U : X.Opens) (h : ∀ V ≤ U, IsIso (φ.app V)) : IsIso ((restrictFunctor U.ι).map φ) :=
  Hom.isIso_iff_isIso_app.2 fun W ↦ h _ (U.ι_image_le W)

/-- Over an open contained in the image of an open immersion, the unit of the
restriction--pushforward adjunction is an isomorphism on sections. -/
theorem isIso_restrictAdjunction_unit_app_app {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (M : Y.Modules) {V : Y.Opens} (hV : V ≤ f.opensRange) :
    IsIso (((restrictAdjunction f).unit.app M).app V) := by
  have h : f ''ᵁ (f ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
    exact inf_eq_right.2 hV
  -- The component restricts sections along `f(f⁻¹ V) ≤ V`, an equality here.
  have : homOfLE (f.image_preimage_le V) = eqToHom h := Subsingleton.elim _ _
  rw [restrictAdjunction_unit_app_app, this]
  exact Functor.map_isIso M.presheaf (eqToHom h).op

/-- Along an open immersion with image `Y`, the unit `N ⟶ j_* (N|_V)` is an isomorphism. -/
theorem isIso_restrictAdjunction_unit_app_of_opensRange_eq_top {V Y : Scheme.{u}} (j : V ⟶ Y)
    [IsOpenImmersion j] (N : Y.Modules) (h : j.opensRange = ⊤) :
    IsIso ((restrictAdjunction j).unit.app N) :=
  Hom.isIso_iff_isIso_app.mpr fun _ ↦
    isIso_restrictAdjunction_unit_app_app j N (h ▸ le_top)

/-- Along an open immersion from an empty scheme, the unit `N ⟶ j_* (N|_V)` is zero: its target
has no nonzero sections. -/
@[simp]
theorem restrictAdjunction_unit_app_eq_zero_of_isEmpty {V Y : Scheme.{u}} (j : V ⟶ Y)
    [IsOpenImmersion j] [IsEmpty V] (N : Y.Modules) :
    (restrictAdjunction j).unit.app N = 0 := by
  refine hom_ext _ _ fun W ↦ ?_
  ext s
  -- The sections of `j_* (N|_V)` over `W` are sections of `N|_V` over the empty open `j⁻¹ W`.
  exact section_ext_of_isEmpty (M := N.restrict j) (U := j ⁻¹ᵁ W)
    (hU := ⟨fun x ↦ isEmptyElim (x.val : V)⟩) _ _

/-- A morphism `M ⟶ N` is killed by the unit `N ⟶ j_* (N|_V)` of an open immersion
`j : V ⟶ Y` exactly when its restriction to `V` vanishes. -/
theorem comp_restrictAdjunction_unit_app_eq_zero_iff {V Y : Scheme.{u}} (j : V ⟶ Y)
    [IsOpenImmersion j] {M N : Y.Modules} (f : M ⟶ N) :
    f ≫ (restrictAdjunction j).unit.app N = 0 ↔ (restrictFunctor j).map f = 0 := by
  have h : (restrictFunctor j).map f =
      ((restrictAdjunction j).homEquiv _ _).symm (f ≫ (restrictAdjunction j).unit.app N) := by
    simp [Adjunction.homEquiv_counit]
  refine ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩
  · rw [h, h', Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]
  · rw [h, Equiv.symm_apply_eq, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero] at h'
    exact h'

/-- For an open cover `U` of `X`, a sheaf of modules `M` embeds into the direct sum of the direct
images of its restrictions to the members of the cover. -/
lemma mono_biproduct_lift_restrictAdjunction_unit {X : Scheme.{u}} {ι : Type*}
    (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤) (M : X.Modules)
    [HasBiproduct fun i ↦ (restrictFunctor (U i).ι ⋙ pushforward (U i).ι).obj M] :
    Mono (biproduct.lift fun i ↦ (restrictAdjunction (U i).ι).unit.app M) := by
  refine ⟨fun {T} a b hab ↦ ?_⟩
  -- A section of `M` is determined by its restrictions to the members of the cover.
  ext W t
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    (fun i ↦ (U i).ι ''ᵁ ((U i).ι ⁻¹ᵁ W)) W (fun i ↦ homOfLE ((U i).ι.image_preimage_le W))
    ?_ _ _ fun i ↦ ?_
  · intro x hx
    obtain ⟨i, hi⟩ :=
      TopologicalSpace.Opens.mem_iSup.mp (hU.symm ▸ TopologicalSpace.Opens.mem_top x)
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ?_⟩
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact ⟨hi, hx⟩
  · have := congrArg (fun φ : T ⟶ _ ↦ (φ ≫ biproduct.π
      (fun i ↦ (restrictFunctor (U i).ι ⋙ pushforward (U i).ι).obj M) i).app W t) hab
    simp only [Category.assoc, biproduct.lift_π, Scheme.Modules.Hom.comp_app,
      restrictAdjunction_unit_app_app] at this
    exact this

/-- Every module vanishes on the empty open. -/
theorem isZero_restrict_bot {X : Scheme.{u}} (M : X.Modules) :
    IsZero (M.restrict (⊥ : X.Opens).ι) :=
  (isZero_restrict_iff M ⊥).mpr fun _ hV ↦ (le_bot_iff.mp hV).symm ▸ Module.subsingleton Γ(X, ⊥) _

/-- The transpose of an isomorphism along an open immersion is an isomorphism on sections
over opens contained in its image. -/
lemma isIso_pullbackPushforwardAdjunction_homEquiv_app {A B : Scheme.{u}} (a : A ⟶ B)
    [IsOpenImmersion a]
    (M : B.Modules) (N : A.Modules) (φ : (Scheme.Modules.pullback a).obj M ⟶ N)
    [IsIso φ] (V : B.Opens) (hV : V ≤ a.opensRange) :
    IsIso (((Scheme.Modules.pullbackPushforwardAdjunction a).homEquiv _ _ φ).app V) := by
  have : IsIso (((Scheme.Modules.restrictAdjunction a).unit.app M).app V) :=
    isIso_restrictAdjunction_unit_app_app a M hV
  have hu := Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction a)
    (Scheme.Modules.pullbackPushforwardAdjunction a) M
  rw [Adjunction.homEquiv_unit, ← hu]
  simp only [Scheme.Modules.Hom.comp_app]
  infer_instance

/-- The pullback adjunction unit along an open immersion is an isomorphism on sections
over any open in its image. -/
theorem isIso_unit_app_app_of_le_opensRange {X Y : Scheme.{u}} (a : X ⟶ Y)
    [IsOpenImmersion a] (M : Y.Modules) {V : Y.Opens} (hV : V ≤ a.opensRange) :
    IsIso (((pullbackPushforwardAdjunction a).unit.app M).app V) := by
  have h := isIso_pullbackPushforwardAdjunction_homEquiv_app a M _ (𝟙 _) V hV
  rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id, Hom.comp_app] at h
  -- Evaluate the identity of module sheaves as the identity of the section group.
  change IsIso (((pullbackPushforwardAdjunction a).unit.app M).app V ≫ 𝟙 _) at h
  simpa only [Category.comp_id] using h

/-- A morphism into the pushforward along an open immersion transposes to an isomorphism
when it is bijective on sections over every open contained in the image. -/
lemma isIso_pullbackPushforwardAdjunction_homEquiv_symm_of_bijective {A B : Scheme.{u}}
    (a : A ⟶ B) [IsOpenImmersion a]
    (M : B.Modules) (N : A.Modules) (π : M ⟶ (Scheme.Modules.pushforward a).obj N)
    (hπ : ∀ V : B.Opens, V ≤ a.opensRange → Function.Bijective (π.app V)) :
    IsIso (((Scheme.Modules.pullbackPushforwardAdjunction a).homEquiv _ _).symm π) := by
  let ψ : M.restrict a ⟶ N :=
    ((Scheme.Modules.restrictAdjunction a).homEquiv _ _).symm π
  have hψ : IsIso ψ := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro W
    -- Restriction sections over W are sections of M over the image a(W).
    -- The adjunction is read through this native module presentation.
    change IsIso ((((Scheme.Modules.restrictAdjunction a).homEquiv _ _).symm π).app W)
    rw [Adjunction.homEquiv_counit, Scheme.Modules.Hom.comp_app,
      Scheme.Modules.restrictAdjunction_counit_app_app]
    -- The counit restricts along a⁻¹(a(W)) = W after applying π on a(W).
    change IsIso (π.app (a ''ᵁ W) ≫
      N.presheaf.map (eqToHom (a.preimage_image_eq W).symm).op)
    rw [ConcreteCategory.isIso_iff_bijective]
    exact (ConcreteCategory.bijective_of_isIso
      (N.presheaf.map (eqToHom (a.preimage_image_eq W).symm).op)).comp
        (hπ _ (a.image_le_opensRange W))
  have hu : (Scheme.Modules.restrictAdjunction a).unit.app M ≫
      (Scheme.Modules.pushforward a).map
        ((Scheme.Modules.restrictFunctorIsoPullback a).hom.app M) =
      (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app M :=
    Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction a)
      (Scheme.Modules.pullbackPushforwardAdjunction a) M
  have hu' : (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app M ≫
      (Scheme.Modules.pushforward a).map
        ((Scheme.Modules.restrictFunctorIsoPullback a).inv.app M) =
      (Scheme.Modules.restrictAdjunction a).unit.app M := by
    rw [← hu, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have h : ((Scheme.Modules.pullbackPushforwardAdjunction a).homEquiv _ _).symm π =
      (Scheme.Modules.restrictFunctorIsoPullback a).inv.app M ≫ ψ := by
    apply ((Scheme.Modules.pullbackPushforwardAdjunction a).homEquiv _ _).injective
    rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, Functor.map_comp,
      ← Category.assoc, hu']
    exact ((Scheme.Modules.restrictAdjunction a).homEquiv _ _).apply_symm_apply π |>.symm
  rw [h]
  infer_instance

/-- Restriction along an isomorphism of schemes reflects isomorphisms of modules. -/
theorem isIso_of_isIso_restrictFunctor_map {X Y : Scheme.{u}} (j : Y ⟶ X) [IsIso j]
    {M N : X.Modules} (φ : M ⟶ N) [IsIso ((restrictFunctor j).map φ)] : IsIso φ := by
  let e : restrictFunctor j ⋙ restrictFunctor (inv j) ≅ 𝟭 X.Modules :=
    restrictFunctorInvCompHomIso (asIso j).symm
  exact (NatIso.isIso_map_iff e φ).mp
    (inferInstanceAs (IsIso ((restrictFunctor (inv j)).map ((restrictFunctor j).map φ))))

/-- A morphism that restricts to an isomorphism over an open `W` restricts to an isomorphism over
every open `V ≤ W`. -/
theorem isIso_restrictFunctor_map_of_le {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    {V W : X.Opens} (h : V ≤ W) [IsIso ((restrictFunctor W.ι).map φ)] :
    IsIso ((restrictFunctor V.ι).map φ) := by
  let k : V.toScheme ⟶ W.toScheme := X.homOfLE h
  have : IsIso ((restrictFunctor W.ι ⋙ restrictFunctor k).map φ) :=
    inferInstanceAs (IsIso ((restrictFunctor k).map ((restrictFunctor W.ι).map φ)))
  have := (NatIso.isIso_map_iff (restrictFunctorComp k W.ι) φ).mpr this
  exact (NatIso.isIso_map_iff (restrictFunctorCongr (X.homOfLE_ι h)) φ).mp this

/-- A morphism restricts to an isomorphism along an open immersion `j` if and only if it
restricts to an isomorphism over the image of `j`. -/
theorem isIso_restrictFunctor_map_iff_opensRange {X U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] {M N : X.Modules} (φ : M ⟶ N) :
    IsIso ((restrictFunctor j).map φ) ↔ IsIso ((restrictFunctor j.opensRange.ι).map φ) := by
  -- `j` is the isomorphism onto its image followed by the inclusion of the image.
  rw [← NatIso.isIso_map_iff (restrictFunctorOpensRangeIso j) φ, CategoryTheory.Functor.comp_map]
  refine ⟨fun h ↦ isIso_of_isIso_restrictFunctor_map j.isoOpensRange.hom _, fun h ↦ ?_⟩
  infer_instance

/-- A submodule `i : N' ⟶ N` through which a morphism `i₁ : N₁ ⟶ N` factors restricts to an
isomorphism over every open over which `i₁` does. -/
theorem isIso_restrictFunctor_map_of_fac {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    {N₁ N' N : X.Modules} {i₁ : N₁ ⟶ N} {i : N' ⟶ N} [Mono i] (g : N₁ ⟶ N') (hg : g ≫ i = i₁)
    [IsIso ((restrictFunctor j).map i₁)] : IsIso ((restrictFunctor j).map i) := by
  have : Mono ((restrictFunctor j).map i) := (restrictFunctor j).map_mono i
  have : Epi ((restrictFunctor j).map i) :=
    epi_of_epi_fac (((restrictFunctor j).map_comp g i).symm.trans (by rw [hg]))
  exact isIso_of_mono_of_epi _

end AlgebraicGeometry.Scheme.Modules
