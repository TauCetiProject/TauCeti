/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.HodgePair.RestrictScalars
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge

/-!
# Base change for Hodge cohomology

Given a homomorphism of commutative rings `f : E →+* k`, pulling back `Ext` along
`TauCeti.CommAlgCat.HodgePair.restrictScalars f` defines the `f`-semilinear base-change map on
Hodge cohomology,
`CategoryTheory.Functor.hodgeCohomologyBaseChange f N q : N.HodgeCohomology q →ₛₗ[f]
  (CommAlgCat.restrictScalars f ⋙ N).HodgeCohomology q`,
which commutes with pullbacks along natural transformations
(`CategoryTheory.Functor.hodgeCohomologyBaseChange_hodgeCohomologyPullback`) and intertwines
scaling by `c : E` with scaling by `f c : k`
(`CategoryTheory.Functor.hodgeCohomologyBaseChange_hodgeCohomologyScale`).

## Main definitions and results

* `CategoryTheory.Functor.hodgeCohomologyBaseChange`: `f`-semilinear base-change map on Hodge
  cohomology, with `CategoryTheory.Functor.toExt_hodgeCohomologyBaseChange`.
* `CategoryTheory.Functor.hodgeCohomologyBaseChange_hodgeCohomologyPullback`: base change commutes
  with `NatTrans.hodgeCohomologyPullback`.
* `CategoryTheory.Functor.hodgeCohomologyBaseChange_hodgeCohomologyScale`: base change intertwines
  `Functor.hodgeCohomologyScale c` with `Functor.hodgeCohomologyScale (f c)`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/Hodge/Site.lean` (`New.Variety.HodgeH.baseChange`,
`New.Variety.HodgeH.baseChange_map`), generalized from an `E`-algebra `k` in universe `0` to an
arbitrary ring homomorphism `f : E →+* k` in any universe and upgraded to an `f`-semilinear map.
-/

public section

open CategoryTheory Abelian TauCeti.Abelian TauCeti.CommAlgCat

universe t t' u

namespace CategoryTheory.Functor

variable {E k : Type u} [CommRing E] [CommRing k]
variable [HasExt.{t} (HodgePair.{u} E ⥤ AddCommGrpCat.{u})]
variable [HasExt.{t'} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})]

/-- Base change on Hodge cohomology along `f : E →+* k`: the `f`-semilinear map
`H^q_Hdg(N) →ₛₗ[f] H^q_Hdg(restrictScalars f ⋙ N)`. -/
noncomputable def hodgeCohomologyBaseChange (f : E →+* k)
    (N : _root_.CommAlgCat.{u} E ⥤ AddCommGrpCat.{u}) (q : ℕ) :
    N.HodgeCohomology.{t} q →ₛₗ[f]
      (_root_.CommAlgCat.restrictScalars f ⋙ N).HodgeCohomology.{t'} q where
  toFun x :=
    (ExtWithAction.toExt _).symm <|
      extComparison (HodgePair.restrictScalars f) (HodgePair.restrictScalarsExteriorIso f).hom
        (whiskerRight (HodgePair.restrictScalarsSqZeroExtIso f).inv N) q
        (ExtWithAction.toExt _ x)
  map_add' x y := by
    apply (ExtWithAction.toExt _).injective
    rw [AddEquiv.apply_symm_apply, _root_.map_add, _root_.map_add, _root_.map_add,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  map_smul' c x := by
    apply (ExtWithAction.toExt _).injective
    simp only [AddEquiv.apply_symm_apply, ExtWithAction.toExt_smul]
    exact extComparison_comp_mk₀ (HodgePair.restrictScalars f)
      (HodgePair.whiskerLeft_restrictScalars_exteriorAction f c)
      (whiskerRight (HodgePair.restrictScalarsSqZeroExtIso f).inv N) (ExtWithAction.toExt _ x)

/-- Underlying `Ext` formula for `hodgeCohomologyBaseChange`. -/
@[simp]
theorem toExt_hodgeCohomologyBaseChange (f : E →+* k)
    (N : _root_.CommAlgCat.{u} E ⥤ AddCommGrpCat.{u}) (q : ℕ) (x : N.HodgeCohomology.{t} q) :
    ExtWithAction.toExt _ (N.hodgeCohomologyBaseChange.{t, t'} f q x) =
      extComparison (HodgePair.restrictScalars f) (HodgePair.restrictScalarsExteriorIso f).hom
        (whiskerRight (HodgePair.restrictScalarsSqZeroExtIso f).inv N) q
        (ExtWithAction.toExt _ x) :=
  (ExtWithAction.toExt _).apply_symm_apply _

/-- Base change commutes with pullback along a natural transformation `α : N' ⟶ N`. -/
theorem hodgeCohomologyBaseChange_hodgeCohomologyPullback (f : E →+* k)
    {N N' : _root_.CommAlgCat.{u} E ⥤ AddCommGrpCat.{u}} (α : N' ⟶ N) (q : ℕ)
    (x : N.HodgeCohomology.{t} q) :
    N'.hodgeCohomologyBaseChange.{t, t'} f q (NatTrans.hodgeCohomologyPullback α q x) =
      NatTrans.hodgeCohomologyPullback (whiskerLeft (_root_.CommAlgCat.restrictScalars f) α) q
        (N.hodgeCohomologyBaseChange.{t, t'} f q x) := by
  apply (ExtWithAction.toExt _).injective
  simp only [toExt_hodgeCohomologyBaseChange, NatTrans.toExt_hodgeCohomologyPullback]
  refine (mk₀_comp_extComparison (HodgePair.restrictScalars f)
    (HodgePair.restrictScalarsExteriorIso f).hom ?_ (ExtWithAction.toExt _ x)).symm
  ext X : 2
  exact (NatTrans.naturality α ((HodgePair.restrictScalarsSqZeroExtIso f).inv.app X)).symm

/-- Base change intertwines scaling by `c : E` with scaling by `f c : k`. -/
theorem hodgeCohomologyBaseChange_hodgeCohomologyScale (f : E →+* k)
    (N : _root_.CommAlgCat.{u} E ⥤ AddCommGrpCat.{u}) (c : E) (q : ℕ)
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
  have hnat : a' ≫ whiskerRight (HodgePair.restrictScalarsSqZeroExtIso f).inv N =
      whiskerRight (HodgePair.restrictScalarsSqZeroExtIso f).inv N ≫
        (HodgePair.restrictScalars f).whiskerLeft γ := by
    refine NatTrans.ext (funext fun X ↦ ?_)
    simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, Functor.comp_map, a', γ]
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    have hscale := congrArg (fun τ ↦ τ.app X) (HodgePair.whiskerRight_scaleEnd_restrictScalars f c)
    simp only [Functor.whiskerRight_app, Functor.whiskerLeft_app] at hscale
    simpa only [Functor.comp_map, Functor.id_obj] using
      ((HodgePair.restrictScalarsSqZeroExtIso f).inv.naturality
        ((HodgePair.scaleEnd (f c)).app X)).trans
        (congrArg ((HodgePair.restrictScalarsSqZeroExtIso f).inv.app X ≫ HodgePair.sqZeroExt.map ·)
          hscale)
  apply (ExtWithAction.toExt _).injective
  rw [toExt_hodgeCohomologyBaseChange, toExt_hodgeCohomologyScale,
    toExt_hodgeCohomologyScale, toExt_hodgeCohomologyBaseChange]
  exact (mk₀_comp_extComparison (HodgePair.restrictScalars f)
    (HodgePair.restrictScalarsExteriorIso f).hom
    (a' := a') (γ := γ) hnat (ExtWithAction.toExt _ x)).symm

end CategoryTheory.Functor
