/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge

/-!
# Base change for Hodge pairs and Hodge cohomology

Given a homomorphism of commutative rings `f : E →+* k`, restriction of scalars turns every Hodge
pair `(A, A^ι)` over `k` into a Hodge pair over `E`, defining a functor
`TauCeti.CommAlgCat.HodgePair.restrictScalars f : HodgePair k ⥤ HodgePair E` that intertwines
square-zero extensions (`restrictScalarsSqZeroExtIso f`), preserves the exterior-algebra
coefficient functor (`restrictScalarsExteriorIso f`), and carries scalar multiplication by `c : E`
to scalar multiplication by `f c : k`.

Pulling back `Ext` along `HodgePair.restrictScalars f` defines the `f`-semilinear base-change map
on Hodge cohomology,
`CategoryTheory.Functor.hodgeCohomologyBaseChange f N q : N.HodgeCohomology q →ₛₗ[f]
  (CommAlgCat.restrictScalars f ⋙ N).HodgeCohomology q`,
which commutes with pullbacks along natural transformations
(`CategoryTheory.Functor.hodgeCohomologyBaseChange_pullback`) and intertwines scaling by `c : E`
with scaling by `f c : k` (`CategoryTheory.Functor.hodgeCohomologyBaseChange_scale`).

## Main definitions and results

* `TauCeti.CommAlgCat.HodgePair.restrictScalars`: restriction-of-scalars functor
  `HodgePair k ⥤ HodgePair E` along `f : E →+* k`.
* `TauCeti.CommAlgCat.HodgePair.restrictScalarsSqZeroExtIso`: natural isomorphism
  `restrictScalars f ⋙ sqZeroExt ≅ sqZeroExt ⋙ CommAlgCat.restrictScalars f`.
* `TauCeti.CommAlgCat.HodgePair.restrictScalarsExteriorIso`: natural isomorphism
  `restrictScalars f ⋙ exteriorAddCommGrp ≅ exteriorAddCommGrp`.
* `TauCeti.CommAlgCat.HodgePair.whiskerLeft_restrictScalars_exteriorAction`: compatibility of
  restriction of scalars with `exteriorAction`.
* `TauCeti.CommAlgCat.HodgePair.whiskerRight_scaleEnd_restrictScalars`: compatibility of
  restriction of scalars with `scaleEnd`.
* `CategoryTheory.Functor.hodgeCohomologyBaseChange`: `f`-semilinear base-change map on Hodge
  cohomology, with `CategoryTheory.Functor.toExt_hodgeCohomologyBaseChange`.
* `CategoryTheory.Functor.hodgeCohomologyBaseChange_pullback`: base change commutes with
  `NatTrans.hodgeCohomologyPullback`.
* `CategoryTheory.Functor.hodgeCohomologyBaseChange_scale`: base change intertwines
  `Functor.hodgeCohomologyScale c` with `Functor.hodgeCohomologyScale (f c)`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/Hodge/Site.lean` (`New.Variety.HodgeTest.baseComparison`,
`New.Variety.HodgeH.baseChange`, `New.Variety.HodgeH.baseChange_map`), generalized from an
`E`-algebra `k` in universe `0` to an arbitrary ring homomorphism `f : E →+* k` in any universe
and upgraded to an `f`-semilinear map.
-/

public section

open CategoryTheory Abelian TauCeti.Abelian TauCeti.CommAlgCat

universe t t' u

namespace TauCeti.CommAlgCat.HodgePair

variable {E k : Type u} [CommRing E] [CommRing k] (f : E →+* k)

/-- Restriction of scalars on Hodge pairs along a ring homomorphism `f : E →+* k`. -/
noncomputable def restrictScalars : HodgePair.{u} k ⥤ HodgePair.{u} E where
  obj X :=
    { baseAlg := _root_.CommAlgCat.restrictScalarsObj f X.baseAlg
      Index := X.Index }
  map g :=
    { alg := _root_.CommAlgCat.restrictScalarsMap f g.alg
      mod := g.mod }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The square-zero extension of a restricted Hodge pair is naturally isomorphic to the restriction
of scalars of the square-zero extension. -/
noncomputable def restrictScalarsSqZeroExtIso :
    restrictScalars f ⋙ sqZeroExt ≅ sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f :=
  NatIso.ofComponents
    (fun X ↦
      { hom := _root_.CommAlgCat.ofHom
          (R := E) (X := (restrictScalars f ⋙ sqZeroExt).obj X)
          (Y := (sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f).obj X)
          { toRingHom := RingHom.id _
            commutes' := fun _ ↦ rfl }
        inv := _root_.CommAlgCat.ofHom
          (R := E) (X := (sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f).obj X)
          (Y := (restrictScalars f ⋙ sqZeroExt).obj X)
          { toRingHom := RingHom.id _
            commutes' := fun _ ↦ rfl }
        hom_inv_id := rfl
        inv_hom_id := rfl })
    fun g ↦ _root_.CommAlgCat.hom_ext (AlgHom.ext fun ⟨a, m⟩ ↦
      (sqZeroExt_map_hom_apply ((restrictScalars f).map g) (a, m)).trans
        (sqZeroExt_map_hom_apply g (a, m)).symm)

/-- Restriction of scalars preserves the exterior-algebra coefficient functor up to canonical
natural isomorphism. -/
noncomputable def restrictScalarsExteriorIso :
    restrictScalars f ⋙ exteriorAddCommGrp ≅ exteriorAddCommGrp :=
  NatIso.ofComponents
    (fun X ↦
      { hom := AddCommGrpCat.ofHom
          (X := (restrictScalars f ⋙ exteriorAddCommGrp).obj X)
          (Y := exteriorAddCommGrp.obj X)
          (AddMonoidHom.id _)
        inv := AddCommGrpCat.ofHom
          (X := exteriorAddCommGrp.obj X)
          (Y := (restrictScalars f ⋙ exteriorAddCommGrp).obj X)
          (AddMonoidHom.id _)
        hom_inv_id := rfl
        inv_hom_id := rfl })
    fun g ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦
      (exteriorAddCommGrp_map_apply ((restrictScalars f).map g) x).trans
        (exteriorAddCommGrp_map_apply g x).symm)

/-- Whiskering `exteriorAction c` on the left by `restrictScalars f` intertwines with
`exteriorAction (f c)` via `restrictScalarsExteriorIso f`. -/
theorem whiskerLeft_restrictScalars_exteriorAction (c : E) :
    (restrictScalars f).whiskerLeft (exteriorAction (k := E) c).asHom ≫
        (restrictScalarsExteriorIso f).hom =
      (restrictScalarsExteriorIso f).hom ≫ (exteriorAction (k := k) (f c)).asHom := by
  refine NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_))
  have h1 := Functor.moduleScalarAction_app_apply
    (exteriorAlg ⋙ forget₂ (AlgCat.{u} E) (ModuleCat.{u} E)) c ((restrictScalars f).obj X) x
  have h2 := Functor.moduleScalarAction_app_apply
    (exteriorAlg ⋙ forget₂ (AlgCat.{u} k) (ModuleCat.{u} k)) (f c) X x
  exact h1.trans h2.symm

/-- Whiskering `scaleEnd (f c)` on the right by `restrictScalars f` agrees with whiskering
`scaleEnd c` on the left by `restrictScalars f`. -/
theorem whiskerRight_scaleEnd_restrictScalars (c : E) :
    Functor.whiskerRight (scaleEnd (f c)) (restrictScalars f) =
      Functor.whiskerLeft (restrictScalars f) (scaleEnd c) := by
  refine NatTrans.ext (funext fun X ↦ hom_ext ?_ fun i ↦ ?_)
  · simp only [Functor.whiskerRight_app, Functor.whiskerLeft_app]
    have halg : ((restrictScalars f).map ((scaleEnd (f c)).app X)).alg =
        _root_.CommAlgCat.restrictScalarsMap f ((scaleEnd (f c)).app X).alg := rfl
    rw [halg, scaleEnd_app_alg, scaleEnd_app_alg]
    rfl
  · simp only [Functor.whiskerRight_app, Functor.whiskerLeft_app]
    exact (scaleEnd_app_mod_apply (f c) X (Pi.single i 1)).trans
      (scaleEnd_app_mod_apply c ((restrictScalars f).obj X) (Pi.single i 1)).symm

end TauCeti.CommAlgCat.HodgePair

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
theorem hodgeCohomologyBaseChange_pullback (f : E →+* k)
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
theorem hodgeCohomologyBaseChange_scale (f : E →+* k)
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
    refine _root_.CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_)
    have h1 := HodgePair.sqZeroExt_map_hom_apply ((HodgePair.scaleEnd (f c)).app X) z
    have h2 := HodgePair.sqZeroExt_map_hom_apply
      ((HodgePair.scaleEnd c).app ((HodgePair.restrictScalars f).obj X)) z
    have ha1 : ((HodgePair.scaleEnd (f c)).app X).alg (TrivSqZeroExt.fst z) =
        TrivSqZeroExt.fst z := by
      rw [HodgePair.scaleEnd_app_alg]; rfl
    have ha2 : ((HodgePair.scaleEnd c).app ((HodgePair.restrictScalars f).obj X)).alg
        (TrivSqZeroExt.fst z) = TrivSqZeroExt.fst z := by
      rw [HodgePair.scaleEnd_app_alg]; rfl
    have hm : ((HodgePair.scaleEnd (f c)).app X).mod (TrivSqZeroExt.snd z) =
        ((HodgePair.scaleEnd c).app ((HodgePair.restrictScalars f).obj X)).mod
          (TrivSqZeroExt.snd z) :=
      (HodgePair.scaleEnd_app_mod_apply (f c) X (TrivSqZeroExt.snd z)).trans
        (HodgePair.scaleEnd_app_mod_apply c ((HodgePair.restrictScalars f).obj X)
          (TrivSqZeroExt.snd z)).symm
    exact h1.trans ((congrArg₂ (· + ·) (congrArg TrivSqZeroExt.inl (ha1.trans ha2.symm))
      (congrArg TrivSqZeroExt.inr hm)).trans h2.symm)
  apply (ExtWithAction.toExt _).injective
  rw [toExt_hodgeCohomologyBaseChange, toExt_hodgeCohomologyScale,
    toExt_hodgeCohomologyScale, toExt_hodgeCohomologyBaseChange]
  exact (mk₀_comp_extComparison (HodgePair.restrictScalars f)
    (HodgePair.restrictScalarsExteriorIso f).hom
    (a' := a') (γ := γ) hnat (ExtWithAction.toExt _ x)).symm

end CategoryTheory.Functor
