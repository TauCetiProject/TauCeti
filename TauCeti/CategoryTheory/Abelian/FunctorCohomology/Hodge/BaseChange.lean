/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.HodgePair.RestrictScalars
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.Basic

/-!
# Base change for Hodge cohomology

Given a homomorphism of commutative rings `f : E →+* k` and a functor
`N : CommAlgCat E ⥤ AddCommGrpCat`, restriction of scalars along `f` induces an `f`-semilinear
base-change map
`N.hodgeCohomologyBaseChange f q : H^q_Hdg(N) →ₛₗ[f] H^q_Hdg(restrictScalars f ⋙ N)`.
It is compatible with pullbacks (`NatTrans.hodgeCohomologyBaseChange_hodgeCohomologyPullback`),
intertwines scaling by `c : E` with scaling by `f c : k`
(`Functor.hodgeCohomologyBaseChange_hodgeCohomologyScale`), and satisfies identity and composition
laws (`Functor.hodgeCohomologyBaseChange_id`, `Functor.hodgeCohomologyBaseChange_comp`).

## Main definitions and results

* `CategoryTheory.Functor.hodgeCohomologyBaseChange`: `f`-semilinear base-change map on
  `HodgeCohomology`, with `@[simp]` characterizing lemmas `toExt_hodgeCohomologyBaseChange` and
  `hodgeCohomologyBaseChange_toExt_symm`.
* `CategoryTheory.NatTrans.hodgeCohomologyBaseChange_hodgeCohomologyPullback`: `@[simp]`
  compatibility of base change with `NatTrans.hodgeCohomologyPullback`.
* `CategoryTheory.Functor.hodgeCohomologyBaseChange_hodgeCohomologyScale`: `@[simp]`
  compatibility of base change with `Functor.hodgeCohomologyScale`.
* `CategoryTheory.Functor.hodgeCohomologyBaseChange_id` and
  `CategoryTheory.Functor.hodgeCohomologyBaseChange_comp`: identity and composition laws for
  base change.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/Hodge/Site.lean` (`New.Variety.HodgeH.baseChange`,
`New.Variety.HodgeH.baseChange_map`), generalized from an `E`-algebra `k` in universe `0` to an
arbitrary ring homomorphism `f : E →+* k` in any universe and upgraded to an `f`-semilinear map.
-/

public section

open CategoryTheory Abelian TauCeti.Abelian TauCeti.CommAlgCat

universe t t' t'' u

namespace CategoryTheory

variable {E k : Type u} [CommRing E] [CommRing k]
variable [HasExt.{t} (HodgePair.{u} E ⥤ AddCommGrpCat.{u})]
variable [HasExt.{t'} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})]

namespace Functor

/-- Base change on Hodge cohomology along a ring homomorphism `f : E →+* k`: an `f`-semilinear
map `H^q_Hdg(N) →ₛₗ[f] H^q_Hdg(CommAlgCat.restrictScalars f ⋙ N)`. -/
noncomputable def hodgeCohomologyBaseChange
    (N : _root_.CommAlgCat.{u} E ⥤ AddCommGrpCat.{u}) (f : E →+* k) (q : ℕ) :
    N.HodgeCohomology.{t} q →ₛₗ[f]
      (_root_.CommAlgCat.restrictScalars f ⋙ N).HodgeCohomology.{t'} q where
  toFun x :=
    (ExtWithAction.toExt _).symm <|
      extComparison f.hodgePairRestrictScalars
        f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom
        (whiskerRight f.hodgePairRestrictScalarsSqZeroExtIso.inv N) q
        (ExtWithAction.toExt _ x)
  map_add' x y := by
    apply (ExtWithAction.toExt _).injective
    simp only [AddEquiv.apply_symm_apply, _root_.map_add]
  map_smul' c x := by
    apply (ExtWithAction.toExt _).injective
    simp only [AddEquiv.apply_symm_apply, ExtWithAction.toExt_smul]
    exact extComparison_comp_mk₀ f.hodgePairRestrictScalars
      (f.whiskerLeft_hodgePairRestrictScalars_exteriorAction c)
      (whiskerRight f.hodgePairRestrictScalarsSqZeroExtIso.inv N) (ExtWithAction.toExt _ x)

/-- Underlying `Ext` formula for `hodgeCohomologyBaseChange`. -/
@[simp]
theorem toExt_hodgeCohomologyBaseChange
    (N : _root_.CommAlgCat.{u} E ⥤ AddCommGrpCat.{u}) (f : E →+* k) (q : ℕ)
    (x : N.HodgeCohomology.{t} q) :
    ExtWithAction.toExt _ (N.hodgeCohomologyBaseChange.{t, t'} f q x) =
      extComparison f.hodgePairRestrictScalars
        f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom
        (whiskerRight f.hodgePairRestrictScalarsSqZeroExtIso.inv N) q
        (ExtWithAction.toExt _ x) :=
  (ExtWithAction.toExt _).apply_symm_apply _

/-- Evaluation of `hodgeCohomologyBaseChange` on a class built with `ExtWithAction.toExt.symm`. -/
@[simp]
theorem hodgeCohomologyBaseChange_toExt_symm
    (N : _root_.CommAlgCat.{u} E ⥤ AddCommGrpCat.{u}) (f : E →+* k) (q : ℕ)
    (y : Ext.{t} (HodgePair.sqZeroExt ⋙ N) (HodgePair.exteriorAddCommGrp (k := E)) q) :
    N.hodgeCohomologyBaseChange.{t, t'} f q ((ExtWithAction.toExt _).symm y) =
      (ExtWithAction.toExt _).symm
        (extComparison f.hodgePairRestrictScalars
          f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom
          (whiskerRight f.hodgePairRestrictScalarsSqZeroExtIso.inv N) q y) := by
  apply (ExtWithAction.toExt _).injective
  simp only [toExt_hodgeCohomologyBaseChange, AddEquiv.apply_symm_apply]

/-- Base change intertwines scaling by `c : E` with scaling by `f c : k`. -/
@[simp]
theorem hodgeCohomologyBaseChange_hodgeCohomologyScale
    (N : _root_.CommAlgCat.{u} E ⥤ AddCommGrpCat.{u}) (f : E →+* k) (c : E) (q : ℕ)
    (x : N.HodgeCohomology.{t} q) :
    N.hodgeCohomologyBaseChange.{t, t'} f q (N.hodgeCohomologyScale c q x) =
      (_root_.CommAlgCat.restrictScalars f ⋙ N).hodgeCohomologyScale (f c) q
        (N.hodgeCohomologyBaseChange.{t, t'} f q x) := by
  let a' : (HodgePair.sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f ⋙ N) ⟶
      (HodgePair.sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f ⋙ N) :=
    whiskerRight (HodgePair.scaleEnd (f c))
      (HodgePair.sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f ⋙ N)
  let γ : (HodgePair.sqZeroExt ⋙ N) ⟶ (HodgePair.sqZeroExt ⋙ N) :=
    whiskerRight (HodgePair.scaleEnd c) (HodgePair.sqZeroExt ⋙ N)
  have hsq :
      whiskerRight (HodgePair.scaleEnd (f c))
          (HodgePair.sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f) ≫
        f.hodgePairRestrictScalarsSqZeroExtIso.inv =
      f.hodgePairRestrictScalarsSqZeroExtIso.inv ≫
        f.hodgePairRestrictScalars.whiskerLeft
          (whiskerRight (HodgePair.scaleEnd c) HodgePair.sqZeroExt) :=
    (Functor.whiskerLeft_comp_whiskerRight
      (HodgePair.scaleEnd (f c)) f.hodgePairRestrictScalarsSqZeroExtIso.inv).symm.trans <|
      congrArg (f.hodgePairRestrictScalarsSqZeroExtIso.inv ≫ ·)
        (congrArg (fun τ ↦ whiskerRight τ HodgePair.sqZeroExt)
          (f.whiskerRight_scaleEnd_hodgePairRestrictScalars c))
  have hnat : a' ≫ whiskerRight f.hodgePairRestrictScalarsSqZeroExtIso.inv N =
      whiskerRight f.hodgePairRestrictScalarsSqZeroExtIso.inv N ≫
        f.hodgePairRestrictScalars.whiskerLeft γ := by
    have h := congrArg (fun τ ↦ whiskerRight τ N) hsq
    simp only [Functor.whiskerRight_comp] at h
    exact h
  apply (ExtWithAction.toExt _).injective
  simp only [toExt_hodgeCohomologyBaseChange, toExt_hodgeCohomologyScale]
  rw [toExt_hodgeCohomologyBaseChange]
  exact (mk₀_comp_extComparison f.hodgePairRestrictScalars
    f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom
    (a' := a') (γ := γ) hnat (ExtWithAction.toExt _ x)).symm

/-- Base change along the identity ring homomorphism agrees with pullback along
`RingHom.commAlgCatRestrictScalarsId`. -/
@[simp]
theorem hodgeCohomologyBaseChange_id
    (N : _root_.CommAlgCat.{u} E ⥤ AddCommGrpCat.{u}) (q : ℕ)
    (x : N.HodgeCohomology.{t} q) :
    N.hodgeCohomologyBaseChange.{t, t} (RingHom.id E) q x =
      NatTrans.hodgeCohomologyPullback
        (whiskerRight ((RingHom.id E).commAlgCatRestrictScalarsId.{u} rfl).hom N) q x := by
  have hα :
      whiskerRight (RingHom.id E).hodgePairRestrictScalarsSqZeroExtIso.inv N ≫
        whiskerRight ((RingHom.id E).hodgePairRestrictScalarsId rfl).hom
          (HodgePair.sqZeroExt ⋙ N) =
      HodgePair.sqZeroExt.whiskerLeft
        (whiskerRight ((RingHom.id E).commAlgCatRestrictScalarsId.{u} rfl).hom N) := by
    have h := congrArg (fun τ ↦ whiskerRight τ N)
      ((RingHom.id E).hodgePairRestrictScalarsSqZeroExtIso_inv_comp_hodgePairRestrictScalarsId rfl)
    simp only [Functor.whiskerRight_comp] at h
    exact h
  apply (ExtWithAction.toExt _).injective
  simp only [toExt_hodgeCohomologyBaseChange, NatTrans.toExt_hodgeCohomologyPullback]
  have hβ : Functor.whiskerRight ((RingHom.id E).hodgePairRestrictScalarsId rfl).hom
      (HodgePair.exteriorAddCommGrp (k := E)) ≫ 𝟙 _ =
      (RingHom.id E).hodgePairRestrictScalarsExteriorAddCommGrpIso.hom := by
    rw [Category.comp_id,
      (RingHom.id E).whiskerRight_hodgePairRestrictScalarsId_exteriorAddCommGrp rfl]
  rw [← hβ, extComparison_whiskerRight_comp, extComparison_id_apply, hα]
  exact congrArg (fun e ↦ (Ext.mk₀ _).comp e (zero_add q))
    (Ext.comp_mk₀_id (ExtWithAction.toExt _ x))

/-- Base change along `g.comp f` agrees with successive base changes along `f` and `g`, up to
pullback along `f.commAlgCatRestrictScalarsComp g`. -/
theorem hodgeCohomologyBaseChange_comp {L : Type u} [CommRing L]
    [HasExt.{t''} (HodgePair.{u} L ⥤ AddCommGrpCat.{u})]
    (N : _root_.CommAlgCat.{u} E ⥤ AddCommGrpCat.{u}) (f : E →+* k) (g : k →+* L) (q : ℕ)
    (x : N.HodgeCohomology.{t} q) :
    (_root_.CommAlgCat.restrictScalars f ⋙ N).hodgeCohomologyBaseChange.{t', t''} g q
        (N.hodgeCohomologyBaseChange.{t, t'} f q x) =
      NatTrans.hodgeCohomologyPullback
        (whiskerRight (f.commAlgCatRestrictScalarsComp.{u} g).inv N) q
        (N.hodgeCohomologyBaseChange.{t, t''} (g.comp f) q x) := by
  have hα :
      (whiskerRight g.hodgePairRestrictScalarsSqZeroExtIso.inv
          (_root_.CommAlgCat.restrictScalars f ⋙ N) ≫
        g.hodgePairRestrictScalars.whiskerLeft
          (whiskerRight f.hodgePairRestrictScalarsSqZeroExtIso.inv N)) ≫
        whiskerRight (f.hodgePairRestrictScalarsComp g).inv (HodgePair.sqZeroExt ⋙ N) =
      HodgePair.sqZeroExt.whiskerLeft
          (whiskerRight (f.commAlgCatRestrictScalarsComp.{u} g).inv N) ≫
        whiskerRight (g.comp f).hodgePairRestrictScalarsSqZeroExtIso.inv N := by
    have h := congrArg (fun τ ↦ whiskerRight τ N)
      (f.hodgePairRestrictScalarsSqZeroExtIso_inv_comp_hodgePairRestrictScalarsComp
        g)
    simp only [Functor.whiskerRight_comp] at h
    exact h
  apply (ExtWithAction.toExt _).injective
  simp only [toExt_hodgeCohomologyBaseChange, NatTrans.toExt_hodgeCohomologyPullback]
  rw [extComparison_extComparison,
    ← f.whiskerRight_hodgePairRestrictScalarsComp_exteriorAddCommGrp g,
    extComparison_whiskerRight_comp, hα]
  let a' : (HodgePair.sqZeroExt ⋙
        (_root_.CommAlgCat.restrictScalars g ⋙ _root_.CommAlgCat.restrictScalars f) ⋙ N) ⟶
      (HodgePair.sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars (g.comp f) ⋙ N) :=
    HodgePair.sqZeroExt.whiskerLeft
      (whiskerRight (f.commAlgCatRestrictScalarsComp.{u} g).inv N)
  let a : (HodgePair.sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars (g.comp f) ⋙ N) ⟶
      ((g.comp f).hodgePairRestrictScalars ⋙ HodgePair.sqZeroExt ⋙ N) :=
    whiskerRight (g.comp f).hodgePairRestrictScalarsSqZeroExtIso.inv N
  have hpull : a' ≫ a = (a' ≫ a) ≫
      (g.comp f).hodgePairRestrictScalars.whiskerLeft (𝟙 (HodgePair.sqZeroExt ⋙ N)) := by
    rw [Functor.whiskerLeft_id', Category.comp_id]
  have hcomp := mk₀_comp_extComparison (g.comp f).hodgePairRestrictScalars
    (g.comp f).hodgePairRestrictScalarsExteriorAddCommGrpIso.hom
    (a' := a') (a := a) (γ := 𝟙 (HodgePair.sqZeroExt ⋙ N)) (b := a' ≫ a)
    hpull (ExtWithAction.toExt _ x)
  rw [Ext.mk₀_id_comp] at hcomp
  exact hcomp.symm

end Functor

namespace NatTrans

/-- Base change commutes with pullback along a natural transformation `α : N' ⟶ N`. -/
@[simp]
theorem hodgeCohomologyBaseChange_hodgeCohomologyPullback
    {N N' : _root_.CommAlgCat.{u} E ⥤ AddCommGrpCat.{u}} (α : N' ⟶ N) (f : E →+* k) (q : ℕ)
    (x : N.HodgeCohomology.{t} q) :
    N'.hodgeCohomologyBaseChange.{t, t'} f q (NatTrans.hodgeCohomologyPullback α q x) =
      NatTrans.hodgeCohomologyPullback
        (Functor.whiskerLeft (_root_.CommAlgCat.restrictScalars f) α) q
        (N.hodgeCohomologyBaseChange.{t, t'} f q x) := by
  apply (ExtWithAction.toExt _).injective
  simp only [Functor.toExt_hodgeCohomologyBaseChange, toExt_hodgeCohomologyPullback]
  refine (Functor.mk₀_comp_extComparison f.hodgePairRestrictScalars
    f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom ?_ (ExtWithAction.toExt _ x)).symm
  exact Functor.whiskerLeft_comp_whiskerRight
    f.hodgePairRestrictScalarsSqZeroExtIso.inv α

end NatTrans

end CategoryTheory
