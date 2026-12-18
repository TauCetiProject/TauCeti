/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.GmGrp
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import TauCeti.AlgebraicGeometry.Sites.Etale.Opens

/-!
# The small and big Zariski sites

The functor from open subsets of a scheme to its open subschemes is representably flat,
continuous, and cocontinuous for the Zariski topologies. Restriction along this functor
identifies the big multiplicative group with the units of the small structure sheaf.

The equivalence `Scheme.GmGrpObjEquiv` on an open subscheme describes its sections,
and `Scheme.GmGrp_map_GmGrpObjEquiv` computes restriction along the inclusion.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

instance representablyFlat_restrictFunctor : RepresentablyFlat X.restrictFunctor := by
  have : RepresentablyFlat (Etale.forget X) := flat_of_preservesFiniteLimits _
  exact RepresentablyFlat.comp (opensToEtale X) (Etale.forget X)

/-- Open-subscheme inclusions send small Zariski covering families to big Zariski covers. -/
theorem coverPreserving_restrictFunctor :
    CoverPreserving (Opens.grothendieckTopology X) (zariskiTopology.over X) X.restrictFunctor where
  cover_preserve {U R} hR := by
    rw [← Sieve.ofArrows_category R, Sieve.functorPushforward_ofArrows,
      GrothendieckTopology.ofArrows_mem_over_iff]
    let V (i : R.arrows.category) : X.Opens := i.obj.left
    let index (i : R.arrows.category) : Σ W, { f : W ⟶ U // R.arrows f } :=
      ⟨i.obj.left, i.obj.hom, i.property⟩
    have hindex : Function.Surjective index := by
      rintro ⟨W, f, hf⟩
      exact ⟨⟨Over.mk f, hf⟩, rfl⟩
    have hgen : Sieve.generate R.arrows ∈ Opens.grothendieckTopology X U := by
      rwa [Sieve.generate_sieve]
    have hU : iSup V = U :=
      (hindex.iSup_comp (TopCat.Presheaf.coveringOfPresieve U R.arrows)).trans
        (TopCat.Presheaf.coveringOfPresieve.iSup_eq_of_mem_grothendieck U R.arrows hgen)
    have hcover (W : X.Opens) (h : iSup V = W) :
        Sieve.ofArrows (fun i ↦ (V i).toScheme)
          (fun i ↦ X.homOfLE (h ▸ le_iSup V i)) ∈ zariskiTopology W.toScheme := by
      subst W
      exact (Scheme.Opens.iSupOpenCover V).mem_grothendieckTopology
    exact hcover U hU

instance isContinuous_restrictFunctor :
    X.restrictFunctor.IsContinuous (Opens.grothendieckTopology X) (zariskiTopology.over X) :=
  Functor.isContinuous_iff_coverPreserving.2 (coverPreserving_restrictFunctor X)

instance isCocontinuous_restrictFunctor :
    X.restrictFunctor.IsCocontinuous (Opens.grothendieckTopology X) (zariskiTopology.over X) where
  cover_lift {U R} hR := by
    obtain ⟨R, rfl⟩ := (Sieve.overEquiv _).symm.surjective R
    rw [GrothendieckTopology.mem_over_iff, OrderIso.apply_symm_apply] at hR
    obtain ⟨(𝒰 : U.toScheme.OpenCover), h𝒰⟩ := exists_cover_of_mem_grothendieckTopology hR
    intro x hx
    obtain ⟨i, y, hy⟩ := 𝒰.exists_eq ⟨x, hx⟩
    let f := 𝒰.f i
    let V : X.Opens := U.ι ''ᵁ f.opensRange
    let j : V ⟶ U := homOfLE (U.ι_image_le _)
    let e := U.ι.isoImage f.opensRange
    let g : V.toScheme ⟶ 𝒰.X i := e.inv ≫ f.isoOpensRange.inv
    have hg : g ≫ f = X.homOfLE j.le := by
      simp only [g, e, Category.assoc, Scheme.Hom.isoOpensRange_inv_comp,
        Scheme.Opens.isoImage_ι_inv_ι]
    refine ⟨V, j, ?_, ?_⟩
    · apply (Sieve.overEquiv_symm_iff R (X.restrictFunctor.map j)).2
      -- The underlying scheme map of the slice restriction is the inclusion `homOfLE j.le`.
      change R (X.homOfLE j.le)
      rw [← hg]
      exact R.downward_closed (h𝒰 _ _ (.mk i)) g
    · exact ⟨f y, ⟨y, rfl⟩, congrArg Subtype.val hy⟩

noncomputable section

/-- The multiplicative-group sheaf restricted from the big Zariski site to the opens. -/
abbrev restrictedZariskiUnits : Sheaf (Opens.grothendieckTopology X) GrpCat.{u} :=
  (X.restrictFunctor.sheafPushforwardContinuous GrpCat.{u}
    (Opens.grothendieckTopology X) (Scheme.zariskiTopology.over X)).obj
      (Scheme.GmGrp X Scheme.zariskiTopology Scheme.zariskiTopology_le_fpqcTopology)

local notation "bigZariskiGmAdd(" X ")" =>
  (ObjectProperty.FullSubcategory.mk (ObjectProperty.FullSubcategory.obj (Scheme.Gm X))
    (Scheme.isSheaf_Gm_of_le X Scheme.zariskiTopology_le_fpqcTopology) :
    Sheaf (Scheme.zariskiTopology.over X) AddCommGrpCat)

local notation "restrictGmPushforwardIso(" X ")" =>
  Iso.app (abelianSheafToGrpSheafPushforwardIso (Opens.grothendieckTopology X)
    (Scheme.zariskiTopology.over X) (Scheme.restrictFunctor X)) bigZariskiGmAdd(X)

/-- The big multiplicative group restricts to the additive sheaf of units. -/
def restrictGmAddIso :
    (X.restrictFunctor.sheafPushforwardContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) (Scheme.zariskiTopology.over X)).obj
        bigZariskiGmAdd(X) ≅
      TauCeti.AlgebraicGeometry.Scheme.regularUnitSheaf X :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight X.restrictFunctorΓ CommRingCat.additiveUnits)

/-- The big multiplicative group restricts to the group sheaf of units. -/
def restrictGmGrpIso :
    X.restrictedZariskiUnits ≅
      (abelianSheafToGrpSheaf (Opens.grothendieckTopology X)).obj
        (TauCeti.AlgebraicGeometry.Scheme.regularUnitSheaf X) :=
  restrictGmPushforwardIso(X).symm ≪≫
    (abelianSheafToGrpSheaf (Opens.grothendieckTopology X)).mapIso X.restrictGmAddIso

/-- The additive forward comparison is induced by the restriction map of rings. -/
theorem restrictGmAddIso_hom_hom :
    X.restrictGmAddIso.hom.hom = (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight X.restrictFunctorΓ.hom CommRingCat.additiveUnits := by
  -- The forgetful functor maps a sheaf morphism to its underlying natural transformation.
  change (sheafToPresheaf _ _).map X.restrictGmAddIso.hom = _
  rw [restrictGmAddIso, Functor.FullyFaithful.preimageIso_hom,
    (fullyFaithfulSheafToPresheaf _ _).map_preimage]
  exact Iso.trans_hom _ _

/-- The additive inverse comparison is induced by the inverse restriction map of rings. -/
theorem restrictGmAddIso_inv_hom :
    X.restrictGmAddIso.inv.hom =
      Functor.whiskerRight X.restrictFunctorΓ.inv CommRingCat.additiveUnits ≫
        (Functor.associator _ _ _).hom := by
  -- As in the forward comparison, use the forgetful functor on the sheaf morphism.
  change (sheafToPresheaf _ _).map X.restrictGmAddIso.inv = _
  rw [restrictGmAddIso, Functor.FullyFaithful.preimageIso_inv,
    (fullyFaithfulSheafToPresheaf _ _).map_preimage]
  exact Iso.trans_inv _ _

/-- The forward group comparison first commutes pushforward with the change to groups. -/
theorem restrictGmGrpIso_hom : X.restrictGmGrpIso.hom =
    restrictGmPushforwardIso(X).inv ≫
      (abelianSheafToGrpSheaf _).map X.restrictGmAddIso.hom := by
  simp only [restrictGmGrpIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]

/-- The inverse group comparison applies the additive inverse before commuting pushforward. -/
theorem restrictGmGrpIso_inv : X.restrictGmGrpIso.inv =
    (abelianSheafToGrpSheaf _).map X.restrictGmAddIso.inv ≫
      restrictGmPushforwardIso(X).hom := by
  simp only [restrictGmGrpIso, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv]

-- In the next four formulas, the source of the ring comparison over `U` is the ring of
-- global sections of the open subscheme `U.unop.toScheme`; its target is `X.presheaf.obj U`.
-- These are the component types of `restrictFunctorΓ`, written as rings of sections so that
-- `Units.map` computes on units of the displayed rings in both directions.

/-- On an open, the additive comparison sends a unit through the restriction
identification of global functions. -/
@[simp↓]
theorem restrictGmAddIso_hom_app (U : X.Opensᵒᵖ)
    (r : Γ(U.unop.toScheme, ⊤)ˣ) :
    X.restrictGmAddIso.hom.hom.app U (Additive.ofMul r) =
      Additive.ofMul (Units.map (show Γ(U.unop.toScheme, ⊤) →+* Γ(X, U.unop) from
        (X.restrictFunctorΓ.hom.app U).hom).toMonoidHom r) := by
  rw [X.restrictGmAddIso_hom_hom, NatTrans.comp_app, Functor.associator_inv_app,
    Category.id_comp, Functor.whiskerRight_app]
  exact congrArg Additive.ofMul
    (CommRingCat.additiveUnits_map_apply (X.restrictFunctorΓ.hom.app U) (Additive.ofMul r))

/-- On an open, the inverse additive comparison uses the inverse identification
of its ring of sections. -/
@[simp↓]
theorem restrictGmAddIso_inv_app (U : X.Opensᵒᵖ) (r : (X.presheaf.obj U)ˣ) :
    X.restrictGmAddIso.inv.hom.app U (Additive.ofMul r) =
      Additive.ofMul (Units.map (show Γ(X, U.unop) →+* Γ(U.unop.toScheme, ⊤) from
        (X.restrictFunctorΓ.inv.app U).hom).toMonoidHom r) := by
  rw [X.restrictGmAddIso_inv_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Category.comp_id, Functor.whiskerRight_app]
  exact congrArg Additive.ofMul
    (CommRingCat.additiveUnits_map_apply (X.restrictFunctorΓ.inv.app U) (Additive.ofMul r))

local notation "restrictedBigZariskiGmAdd(" X ")" =>
  Functor.obj (Functor.sheafPushforwardContinuous (Scheme.restrictFunctor X) AddCommGrpCat
    (Opens.grothendieckTopology X) (Scheme.zariskiTopology.over X)) bigZariskiGmAdd(X)

/-- The forward group comparison takes a big-site unit to the corresponding unit
in the small structure sheaf. -/
@[simp↓]
theorem restrictGmGrpIso_hom_app (U : X.Opensᵒᵖ) (r : Γ(U.unop.toScheme, ⊤)ˣ) :
    X.restrictGmGrpIso.hom.hom.app U
        (GmGrpObjEquiv (hJ := zariskiTopology_le_fpqcTopology) (X.restrictFunctor.obj U.unop) r) =
      abelianSheafToGrpSheafObjEquiv
        (TauCeti.AlgebraicGeometry.Scheme.regularUnitSheaf X) U
        (.ofAdd (Additive.ofMul (Units.map
          (show Γ(U.unop.toScheme, ⊤) →+* Γ(X, U.unop) from
            (X.restrictFunctorΓ.hom.app U).hom).toMonoidHom r))) := by
  have h : restrictGmPushforwardIso(X).hom.hom.app U
      (abelianSheafToGrpSheafObjEquiv restrictedBigZariskiGmAdd(X) U (.ofAdd (.ofMul r))) =
      GmGrpObjEquiv (hJ := zariskiTopology_le_fpqcTopology) (X.restrictFunctor.obj U.unop) r :=
    (abelianSheafToGrpSheafPushforwardIso_hom_app_hom_app _ _ X.restrictFunctor bigZariskiGmAdd(X) U
      (.ofAdd (.ofMul r))).trans (GmGrpObjEquiv_apply _ _).symm
  rw [← h, X.restrictGmGrpIso_hom]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, GrpCat.comp_apply]
  have hcancel : restrictGmPushforwardIso(X).inv.hom.app U
      (restrictGmPushforwardIso(X).hom.hom.app U
        (abelianSheafToGrpSheafObjEquiv restrictedBigZariskiGmAdd(X) U (.ofAdd (.ofMul r)))) =
      abelianSheafToGrpSheafObjEquiv restrictedBigZariskiGmAdd(X) U (.ofAdd (.ofMul r)) := by
    rw [← GrpCat.comp_apply, ← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom,
      Iso.hom_inv_id]
    rw [ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app, GrpCat.id_apply]
  rw [hcancel, abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv]
  exact congrArg (fun b ↦ abelianSheafToGrpSheafObjEquiv _ U (.ofAdd b))
    (X.restrictGmAddIso_hom_app U r)

/-- The inverse group comparison takes a small-site unit to the corresponding unit
on the open subscheme. -/
@[simp↓]
theorem restrictGmGrpIso_inv_app (U : X.Opensᵒᵖ) (r : (X.presheaf.obj U)ˣ) :
    X.restrictGmGrpIso.inv.hom.app U
        (abelianSheafToGrpSheafObjEquiv
          (TauCeti.AlgebraicGeometry.Scheme.regularUnitSheaf X) U
          (.ofAdd (Additive.ofMul r))) =
      GmGrpObjEquiv (hJ := zariskiTopology_le_fpqcTopology) (X.restrictFunctor.obj U.unop)
        (Units.map (show Γ(X, U.unop) →+* Γ(U.unop.toScheme, ⊤) from
          (X.restrictFunctorΓ.inv.app U).hom).toMonoidHom r) := by
  rw [X.restrictGmGrpIso_inv]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, GrpCat.comp_apply,
    abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv]
  -- The input's additive tag is stripped by `Multiplicative.toAdd` in the map formula.
  refine (congrArg (fun b ↦ restrictGmPushforwardIso(X).hom.hom.app U
      (abelianSheafToGrpSheafObjEquiv restrictedBigZariskiGmAdd(X) U (.ofAdd b)))
    (X.restrictGmAddIso_inv_app U r)).trans ?_
  exact (abelianSheafToGrpSheafPushforwardIso_hom_app_hom_app _ _ X.restrictFunctor
    bigZariskiGmAdd(X) U _).trans (GmGrpObjEquiv_apply _ _).symm

end

end AlgebraicGeometry.Scheme
