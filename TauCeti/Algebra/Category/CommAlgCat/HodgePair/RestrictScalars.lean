/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.AlgCat.RestrictScalars
public import TauCeti.Algebra.Category.CommAlgCat.HodgePair.Basic
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars

/-!
# Restriction of scalars on Hodge pairs

Given a homomorphism of commutative rings `f : E →+* k`, restriction of scalars turns every Hodge
pair `(A, A^ι)` over `k` into a Hodge pair over `E`, defining a functor
`f.hodgePairRestrictScalars : HodgePair k ⥤ HodgePair E` with identity and composition
isomorphisms (`RingHom.hodgePairRestrictScalarsId`, `RingHom.hodgePairRestrictScalarsComp`), natural
isomorphisms intertwining square-zero extensions (`f.hodgePairRestrictScalarsSqZeroExtIso`) and the
exterior algebra functor (`f.hodgePairRestrictScalarsExteriorAlgIso`, forgetting to
`f.hodgePairRestrictScalarsExteriorAddCommGrpIso`), and compatibility with `exteriorAction` and
`scaleEnd`.

## Main definitions and results

* `RingHom.hodgePairRestrictScalars`: restriction-of-scalars functor `HodgePair k ⥤ HodgePair E`
  along `f : E →+* k`, with `@[simp]` characterizing lemmas `hodgePairRestrictScalars_obj_baseAlg`,
  `hodgePairRestrictScalars_obj_Index`, `hodgePairRestrictScalars_map_alg`, and
  `hodgePairRestrictScalars_map_mod`.
* `RingHom.hodgePairRestrictScalarsId` and `RingHom.hodgePairRestrictScalarsComp`:
  identity and composition natural isomorphisms for `hodgePairRestrictScalars`.
* `RingHom.hodgePairRestrictScalarsSqZeroExtIso`: natural isomorphism
  `f.hodgePairRestrictScalars ⋙ sqZeroExt ≅ sqZeroExt ⋙ CommAlgCat.restrictScalars f`.
* `RingHom.hodgePairRestrictScalarsExteriorAlgIso` and
  `RingHom.hodgePairRestrictScalarsExteriorAddCommGrpIso`: natural isomorphisms intertwining
  `exteriorAlg` (in `AlgCat`) and `exteriorAddCommGrp` (in `AddCommGrpCat`), together with
  `RingHom.hodgePairRestrictScalarsExteriorAddCommGrpIso_def`.
* `RingHom.whiskerLeft_hodgePairRestrictScalars_exteriorAction` and
  `RingHom.whiskerRight_scaleEnd_hodgePairRestrictScalars`: compatibility with `exteriorAction` and
  `scaleEnd`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/Hodge/Site.lean` (`New.Variety.HodgeTest.baseComparison`), generalized from an
`E`-algebra `k` in universe `0` to an arbitrary ring homomorphism `f : E →+* k` in any universe.
-/

public section

open CategoryTheory TauCeti.CommAlgCat TauCeti.CommAlgCat.HodgePair

universe u

namespace TauCeti.CommAlgCat.HodgePair

/-- Lift an isomorphism of `CommAlgCat` structures on the same carrier `R` whose maps act as the
identity on elements to an isomorphism of Hodge pairs with `mod := id`. -/
private noncomputable def isoOfBaseAlgIso {k : Type u} [CommRing k]
    {R : Type u} [CommRing R] {alg₁ alg₂ : Algebra k R}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    (e : (@_root_.CommAlgCat.of k _ R _ alg₁) ≅ (@_root_.CommAlgCat.of k _ R _ alg₂))
    (hhom : ∀ r : R, e.hom.hom r = r) (hinv : ∀ r : R, e.inv.hom r = r) :
    ({ baseAlg := @_root_.CommAlgCat.of k _ R _ alg₁, Index := ι } : HodgePair.{u} k) ≅
      { baseAlg := @_root_.CommAlgCat.of k _ R _ alg₂, Index := ι } where
  hom :=
    { alg := e.hom
      mod :=
        { toFun := id
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun r x ↦ by simp [hhom] } }
  inv :=
    { alg := e.inv
      mod :=
        { toFun := id
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun r x ↦ by simp [hinv] } }
  hom_inv_id := hom_ext e.hom_inv_id fun _ ↦ rfl
  inv_hom_id := hom_ext e.inv_hom_id fun _ ↦ rfl

/-- If a morphism of Hodge pairs on the same underlying ring and index set acts as the identity on
both components, then `exteriorAddCommGrp.map` acts as the identity. -/
private theorem exteriorAddCommGrp_map_of_eq_id {k : Type u} [CommRing k]
    {R : Type u} [CommRing R] {alg₁ alg₂ : Algebra k R}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    (φ : ({ baseAlg := @_root_.CommAlgCat.of k _ R _ alg₁, Index := ι } : HodgePair.{u} k) ⟶
      { baseAlg := @_root_.CommAlgCat.of k _ R _ alg₂, Index := ι })
    (halg : ∀ a : R, φ.alg.hom a = a) (hmod : ∀ v : ι → R, φ.mod v = v)
    (x : ExteriorAlgebra R (ι → R)) :
    exteriorAddCommGrp.map φ x = x := by
  rw [exteriorAddCommGrp_map_apply]
  refine ExteriorAlgebra.induction (fun r ↦ ?_) (fun v ↦ ?_) (fun a b ha hb ↦ ?_)
    (fun a b ha hb ↦ ?_) x
  · exact (ExteriorAlgebra.semilinearMap_algebraMap _ r).trans (congrArg _ (halg r))
  · exact (ExteriorAlgebra.semilinearMap_ι _ v).trans (congrArg _ (hmod v))
  · exact (map_mul (ExteriorAlgebra.semilinearMap _) a b).trans (congrArg₂ (· * ·) ha hb)
  · exact (_root_.map_add _ a b).trans (congrArg₂ (· + ·) ha hb)

/-- If a morphism of Hodge pairs on the same underlying ring and index set acts as the identity on
both components, then `sqZeroExt.map` acts as the identity. -/
private theorem sqZeroExt_map_hom_of_eq_id {k : Type u} [CommRing k]
    {R : Type u} [CommRing R] {alg₁ alg₂ : Algebra k R}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    (φ : ({ baseAlg := @_root_.CommAlgCat.of k _ R _ alg₁, Index := ι } : HodgePair.{u} k) ⟶
      { baseAlg := @_root_.CommAlgCat.of k _ R _ alg₂, Index := ι })
    (halg : ∀ a : R, φ.alg.hom a = a) (hmod : ∀ v : ι → R, φ.mod v = v)
    (z : TrivSqZeroExt R (ι → R)) :
    (sqZeroExt.map φ).hom z = z := by
  rw [sqZeroExt_map_hom_apply]
  simp only [halg, hmod]
  exact TrivSqZeroExt.inl_fst_add_inr_snd_eq z

end TauCeti.CommAlgCat.HodgePair

namespace RingHom

variable {E k : Type u} [CommRing E] [CommRing k] (f : E →+* k)

/-- Restriction of scalars on Hodge pairs along a ring homomorphism `f : E →+* k`. -/
@[expose] noncomputable def hodgePairRestrictScalars : HodgePair.{u} k ⥤ HodgePair.{u} E where
  obj X :=
    { baseAlg := _root_.CommAlgCat.restrictScalarsObj f X.baseAlg
      Index := X.Index }
  map g :=
    { alg := _root_.CommAlgCat.restrictScalarsMap f g.alg
      mod := g.mod }
  map_id X := hom_ext ((_root_.CommAlgCat.restrictScalars f).map_id X.baseAlg) fun _ ↦ rfl
  map_comp g h := hom_ext ((_root_.CommAlgCat.restrictScalars f).map_comp g.alg h.alg) fun _ ↦ rfl

/-- The underlying algebra of `f.hodgePairRestrictScalars.obj X` is
`CommAlgCat.restrictScalarsObj f X.baseAlg`. -/
@[simp]
theorem hodgePairRestrictScalars_obj_baseAlg (X : HodgePair.{u} k) :
    (f.hodgePairRestrictScalars.obj X).baseAlg = _root_.CommAlgCat.restrictScalarsObj f X.baseAlg :=
  (rfl)

/-- The index type of `f.hodgePairRestrictScalars.obj X` is `X.Index`. -/
@[simp]
theorem hodgePairRestrictScalars_obj_Index (X : HodgePair.{u} k) :
    (f.hodgePairRestrictScalars.obj X).Index = X.Index :=
  (rfl)

/-- The algebra component of `f.hodgePairRestrictScalars.map g` is
`CommAlgCat.restrictScalarsMap f g.alg`. -/
@[simp]
theorem hodgePairRestrictScalars_map_alg {X Y : HodgePair.{u} k} (g : X ⟶ Y) :
    (f.hodgePairRestrictScalars.map g).alg = _root_.CommAlgCat.restrictScalarsMap f g.alg :=
  (rfl)

/-- The module-index component of `f.hodgePairRestrictScalars.map g` is `g.mod`. -/
@[simp]
theorem hodgePairRestrictScalars_map_mod {X Y : HodgePair.{u} k} (g : X ⟶ Y) :
    (f.hodgePairRestrictScalars.map g).mod = g.mod :=
  (rfl)

/-- Restricting scalars on Hodge pairs along `g.comp f` is naturally isomorphic to restricting
along `g` and then along `f`. -/
noncomputable def hodgePairRestrictScalarsComp {L : Type u} [CommRing L] (g : k →+* L) :
    (g.comp f).hodgePairRestrictScalars ≅
      g.hodgePairRestrictScalars ⋙ f.hodgePairRestrictScalars :=
  NatIso.ofComponents
    (fun X ↦ HodgePair.isoOfBaseAlgIso
      ((f.commAlgCatRestrictScalarsComp.{u} g).app X.baseAlg)
      (f.commAlgCatRestrictScalarsComp_hom_app_hom_apply g X.baseAlg)
      (f.commAlgCatRestrictScalarsComp_inv_app_hom_apply g X.baseAlg))
    fun h ↦ hom_ext ((f.commAlgCatRestrictScalarsComp.{u} g).hom.naturality h.alg)
      fun _ ↦ rfl

/-- The algebra component of `(f.hodgePairRestrictScalarsComp g).hom.app X` is
`(f.commAlgCatRestrictScalarsComp g).hom.app X.baseAlg`. -/
@[simp]
theorem hodgePairRestrictScalarsComp_hom_app_alg {L : Type u} [CommRing L] (g : k →+* L)
    (X : HodgePair.{u} L) :
    ((f.hodgePairRestrictScalarsComp g).hom.app X).alg =
      (f.commAlgCatRestrictScalarsComp.{u} g).hom.app X.baseAlg :=
  (rfl)

/-- The module component of `(f.hodgePairRestrictScalarsComp g).hom.app X` acts as the identity. -/
@[simp]
theorem hodgePairRestrictScalarsComp_hom_app_mod_apply {L : Type u} [CommRing L]
    (g : k →+* L) (X : HodgePair.{u} L) (v : X.Index → X.baseAlg) :
    ((f.hodgePairRestrictScalarsComp g).hom.app X).mod v = v :=
  (rfl)

/-- The algebra component of `(f.hodgePairRestrictScalarsComp g).inv.app X` is
`(f.commAlgCatRestrictScalarsComp g).inv.app X.baseAlg`. -/
@[simp]
theorem hodgePairRestrictScalarsComp_inv_app_alg {L : Type u} [CommRing L] (g : k →+* L)
    (X : HodgePair.{u} L) :
    ((f.hodgePairRestrictScalarsComp g).inv.app X).alg =
      (f.commAlgCatRestrictScalarsComp.{u} g).inv.app X.baseAlg :=
  (rfl)

/-- The module component of `(f.hodgePairRestrictScalarsComp g).inv.app X` acts as the identity. -/
@[simp]
theorem hodgePairRestrictScalarsComp_inv_app_mod_apply {L : Type u} [CommRing L]
    (g : k →+* L) (X : HodgePair.{u} L) (v : X.Index → X.baseAlg) :
    ((f.hodgePairRestrictScalarsComp g).inv.app X).mod v = v :=
  (rfl)

/-- The square-zero extension of a restricted Hodge pair is naturally isomorphic to the restriction
of scalars of the square-zero extension. -/
noncomputable def hodgePairRestrictScalarsSqZeroExtIso :
    f.hodgePairRestrictScalars ⋙ sqZeroExt ≅ sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f :=
  NatIso.ofComponents
    (fun X ↦
      _root_.CommAlgCat.isoMk <|
        AlgEquiv.ofCommutes (R := E)
          (A₁ := (f.hodgePairRestrictScalars ⋙ sqZeroExt).obj X)
          (A₂ := (sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f).obj X)
          (RingEquiv.refl _) fun r ↦ by
            have h1 := TrivSqZeroExt.algebraMap_eq_inl' (S := E)
              (R := _root_.CommAlgCat.restrictScalarsObj f X.baseAlg)
              (M := X.Index → _root_.CommAlgCat.restrictScalarsObj f X.baseAlg) r
            have h2 := TrivSqZeroExt.algebraMap_eq_inl' (S := k) (R := X.baseAlg)
              (M := X.Index → X.baseAlg) (f r)
            have h3 := _root_.CommAlgCat.algebraMap_restrictScalarsObj f (sqZeroExt.obj X) r
            have h4 := _root_.CommAlgCat.algebraMap_restrictScalarsObj f X.baseAlg r
            exact h1.trans ((congrArg TrivSqZeroExt.inl h4).trans (h2.symm.trans h3.symm)))
    fun g ↦ _root_.CommAlgCat.hom_ext (AlgHom.ext fun z ↦ by
      simp only [_root_.CommAlgCat.hom_comp, AlgHom.comp_apply, Functor.comp_map]
      have h1 := sqZeroExt_map_hom_apply (f.hodgePairRestrictScalars.map g) z
      have h2 := sqZeroExt_map_hom_apply g z
      have h3 := _root_.CommAlgCat.restrictScalarsMap_hom_apply f (sqZeroExt.map g) z
      exact h1.trans (by
        simp only [hodgePairRestrictScalars_map_alg, hodgePairRestrictScalars_map_mod]
        rw [_root_.CommAlgCat.restrictScalarsMap_hom_apply]
        exact (h3.trans h2).symm))

/-- The forward component of `f.hodgePairRestrictScalarsSqZeroExtIso` acts as the identity on
elements. -/
@[simp]
theorem hodgePairRestrictScalarsSqZeroExtIso_hom_app_hom_apply (X : HodgePair.{u} k)
    (z : (f.hodgePairRestrictScalars ⋙ sqZeroExt).obj X) :
    (f.hodgePairRestrictScalarsSqZeroExtIso.hom.app X).hom z = z :=
  (rfl)

/-- The inverse component of `f.hodgePairRestrictScalarsSqZeroExtIso` acts as the identity on
elements. -/
@[simp]
theorem hodgePairRestrictScalarsSqZeroExtIso_inv_app_hom_apply (X : HodgePair.{u} k)
    (z : (sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f).obj X) :
    (f.hodgePairRestrictScalarsSqZeroExtIso.inv.app X).hom z = z :=
  (rfl)

/-- Restriction of scalars intertwines the exterior-algebra functor `exteriorAlg` in `AlgCat`. -/
noncomputable def hodgePairRestrictScalarsExteriorAlgIso :
    f.hodgePairRestrictScalars ⋙ exteriorAlg ≅ exteriorAlg ⋙ AlgCat.restrictScalars.{u} f :=
  NatIso.ofComponents
    (fun X ↦
      (@AlgEquiv.ofCommutes E (exteriorAlg.obj (f.hodgePairRestrictScalars.obj X))
        ((AlgCat.restrictScalars.{u} f).obj (exteriorAlg.obj X)) _ _ _
        (exteriorAlg.obj (f.hodgePairRestrictScalars.obj X)).isAlgebra
        ((AlgCat.restrictScalars.{u} f).obj (exteriorAlg.obj X)).isAlgebra
        (RingEquiv.refl _) fun r ↦ by
          have h1 := IsScalarTower.algebraMap_apply E
            (_root_.CommAlgCat.restrictScalarsObj f X.baseAlg)
            (ExteriorAlgebra (_root_.CommAlgCat.restrictScalarsObj f X.baseAlg)
              (X.Index → _root_.CommAlgCat.restrictScalarsObj f X.baseAlg)) r
          have h2 := IsScalarTower.algebraMap_apply k X.baseAlg
            (ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) (f r)
          have h3 := _root_.CommAlgCat.algebraMap_restrictScalarsObj f X.baseAlg r
          have h4 := f.algCatRestrictScalars_algebraMap (exteriorAlg.obj X) r
          exact h1.trans ((congrArg (algebraMap X.baseAlg _) h3).trans
            (h2.symm.trans h4.symm))).toAlgebraIso)
    fun g ↦ AlgCat.hom_ext _ (AlgHom.ext fun x ↦ by
      simp only [AlgCat.hom_comp, AlgHom.comp_apply, Functor.comp_map, AlgCat.restrictScalars_map]
      have h1 := exteriorAlg_map_hom_apply (f.hodgePairRestrictScalars.map g) x
      have h2 := exteriorAlg_map_hom_apply g x
      exact h1.trans (by rw [hodgePairRestrictScalars_map_mod]; exact h2.symm))

/-- The forward component of `f.hodgePairRestrictScalarsExteriorAlgIso` acts as the identity on
elements. -/
@[simp]
theorem hodgePairRestrictScalarsExteriorAlgIso_hom_app_hom_apply (X : HodgePair.{u} k)
    (x : (f.hodgePairRestrictScalars ⋙ exteriorAlg).obj X) :
    (f.hodgePairRestrictScalarsExteriorAlgIso.hom.app X).hom x = x :=
  (rfl)

/-- The inverse component of `f.hodgePairRestrictScalarsExteriorAlgIso` acts as the identity on
elements. -/
@[simp]
theorem hodgePairRestrictScalarsExteriorAlgIso_inv_app_hom_apply (X : HodgePair.{u} k)
    (x : (exteriorAlg ⋙ AlgCat.restrictScalars.{u} f).obj X) :
    (f.hodgePairRestrictScalarsExteriorAlgIso.inv.app X).hom x = x :=
  (rfl)

/-- Restriction of scalars preserves the exterior-algebra coefficient functor in `AddCommGrpCat`,
obtained by whiskering `f.hodgePairRestrictScalarsExteriorAlgIso` by the forgetful functor to
`AddCommGrpCat` and composing with `f.algCatRestrictScalarsForgetAddCommGrpIso`. -/
noncomputable def hodgePairRestrictScalarsExteriorAddCommGrpIso :
    f.hodgePairRestrictScalars ⋙ exteriorAddCommGrp ≅ exteriorAddCommGrp :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight f.hodgePairRestrictScalarsExteriorAlgIso
      (forget₂ (AlgCat.{u} E) (ModuleCat.{u} E) ⋙
        forget₂ (ModuleCat.{u} E) AddCommGrpCat.{u}) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft exteriorAlg f.algCatRestrictScalarsForgetAddCommGrpIso

/-- Defining equation identifying `f.hodgePairRestrictScalarsExteriorAddCommGrpIso` with the
whiskering of `f.hodgePairRestrictScalarsExteriorAlgIso` by the forgetful functor to
`AddCommGrpCat`. -/
theorem hodgePairRestrictScalarsExteriorAddCommGrpIso_def :
    f.hodgePairRestrictScalarsExteriorAddCommGrpIso =
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight f.hodgePairRestrictScalarsExteriorAlgIso
          (forget₂ (AlgCat.{u} E) (ModuleCat.{u} E) ⋙
            forget₂ (ModuleCat.{u} E) AddCommGrpCat.{u}) ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft exteriorAlg f.algCatRestrictScalarsForgetAddCommGrpIso := by
  rfl

/-- The forward component of `f.hodgePairRestrictScalarsExteriorAddCommGrpIso` acts as the identity
on elements. -/
@[simp]
theorem hodgePairRestrictScalarsExteriorAddCommGrpIso_hom_app_apply (X : HodgePair.{u} k)
    (x : (f.hodgePairRestrictScalars ⋙ exteriorAddCommGrp).obj X) :
    (f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom.app X) x = x := by
  simp only [hodgePairRestrictScalarsExteriorAddCommGrpIso_def, Iso.trans_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply, Functor.associator_hom_app, Iso.symm_hom,
    Functor.associator_inv_app, Category.id_comp, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.comp_map, AlgCat.forget₂_module_map, ModuleCat.forget₂_map,
    AddCommGrpCat.hom_ofHom, ModuleCat.hom_ofHom]
  exact (f.algCatRestrictScalarsForgetAddCommGrpIso_hom_app_apply (exteriorAlg.obj X) _).trans
    (f.hodgePairRestrictScalarsExteriorAlgIso_hom_app_hom_apply X x)

/-- The inverse component of `f.hodgePairRestrictScalarsExteriorAddCommGrpIso` acts as the identity
on elements. -/
@[simp]
theorem hodgePairRestrictScalarsExteriorAddCommGrpIso_inv_app_apply (X : HodgePair.{u} k)
    (x : exteriorAddCommGrp.obj X) :
    (f.hodgePairRestrictScalarsExteriorAddCommGrpIso.inv.app X) x = x := by
  simp only [hodgePairRestrictScalarsExteriorAddCommGrpIso_def, Iso.trans_inv, NatTrans.comp_app,
    ConcreteCategory.comp_apply, Functor.associator_hom_app, Iso.symm_inv,
    Functor.associator_inv_app, Category.comp_id, Functor.isoWhiskerRight_inv,
    Functor.whiskerRight_app, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app,
    Functor.comp_map, AlgCat.forget₂_module_map, ModuleCat.forget₂_map,
    AddCommGrpCat.hom_ofHom, ModuleCat.hom_ofHom]
  rw [f.algCatRestrictScalarsForgetAddCommGrpIso_inv_app_apply]
  exact f.hodgePairRestrictScalarsExteriorAlgIso_inv_app_hom_apply X x

/-- Whiskering `exteriorAction c` on the left by `f.hodgePairRestrictScalars` intertwines with
`exteriorAction (f c)` via `f.hodgePairRestrictScalarsExteriorAddCommGrpIso`. -/
theorem whiskerLeft_hodgePairRestrictScalars_exteriorAction (c : E) :
    f.hodgePairRestrictScalars.whiskerLeft (exteriorAction (k := E) c).asHom ≫
        f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom =
      f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom ≫
        (exteriorAction (k := k) (f c)).asHom := by
  refine NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerLeft_app,
    exteriorAction]
  rw [Functor.moduleScalarAction_app_apply, Functor.moduleScalarAction_app_apply,
    hodgePairRestrictScalarsExteriorAddCommGrpIso_hom_app_apply,
    hodgePairRestrictScalarsExteriorAddCommGrpIso_hom_app_apply]
  have hmap := (f.hodgePairRestrictScalarsExteriorAlgIso.hom.app X).hom.toLinearMap.map_smul c x
  simp only [AlgHom.toLinearMap_apply,
    hodgePairRestrictScalarsExteriorAlgIso_hom_app_hom_apply] at hmap
  exact hmap.trans (f.algCatRestrictScalars_smul (exteriorAlg.obj X) c x)

/-- Whiskering `scaleEnd (f c)` on the right by `f.hodgePairRestrictScalars` agrees with whiskering
`scaleEnd c` on the left by `f.hodgePairRestrictScalars`. -/
theorem whiskerRight_scaleEnd_hodgePairRestrictScalars (c : E) :
    Functor.whiskerRight (scaleEnd (f c)) f.hodgePairRestrictScalars =
      f.hodgePairRestrictScalars.whiskerLeft (scaleEnd c) := by
  refine NatTrans.ext (funext fun X ↦ hom_ext ?_ fun i ↦ ?_)
  · simp only [Functor.whiskerRight_app, Functor.whiskerLeft_app, hodgePairRestrictScalars_map_alg,
      scaleEnd_app_alg]
    exact (_root_.CommAlgCat.restrictScalars f).map_id X.baseAlg
  · simp only [Functor.whiskerRight_app, Functor.whiskerLeft_app, hodgePairRestrictScalars_map_mod]
    have h1 := scaleEnd_app_mod_apply (f c) X (Pi.single i 1)
    have h2 := scaleEnd_app_mod_apply c (f.hodgePairRestrictScalars.obj X) (Pi.single i 1)
    have h3 := _root_.CommAlgCat.algebraMap_restrictScalarsObj f X.baseAlg c
    exact h1.trans ((congrArg (· • Pi.single i (1 : X.baseAlg)) h3.symm).trans h2.symm)

/-- Coherence of `hodgePairRestrictScalarsExteriorAddCommGrpIso` with
`hodgePairRestrictScalarsComp`. -/
theorem whiskerRight_hodgePairRestrictScalarsComp_exteriorAddCommGrp {L : Type u} [CommRing L]
    (g : k →+* L) :
    Functor.whiskerRight (f.hodgePairRestrictScalarsComp g).inv (exteriorAddCommGrp (k := E)) ≫
        (g.comp f).hodgePairRestrictScalarsExteriorAddCommGrpIso.hom =
      g.hodgePairRestrictScalars.whiskerLeft f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom ≫
        g.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom := by
  refine NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun y ↦ ?_))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  rw [hodgePairRestrictScalarsExteriorAddCommGrpIso_hom_app_apply,
    hodgePairRestrictScalarsExteriorAddCommGrpIso_hom_app_apply,
    hodgePairRestrictScalarsExteriorAddCommGrpIso_hom_app_apply]
  exact HodgePair.exteriorAddCommGrp_map_of_eq_id ((f.hodgePairRestrictScalarsComp g).inv.app X)
    (f.commAlgCatRestrictScalarsComp_inv_app_hom_apply g X.baseAlg)
    (f.hodgePairRestrictScalarsComp_inv_app_mod_apply g X) y

/-- Coherence of `hodgePairRestrictScalarsSqZeroExtIso` with `hodgePairRestrictScalarsComp`. -/
theorem hodgePairRestrictScalarsSqZeroExtIso_inv_comp_hodgePairRestrictScalarsComp
    {L : Type u} [CommRing L] (g : k →+* L) :
    (Functor.whiskerRight g.hodgePairRestrictScalarsSqZeroExtIso.inv
        (_root_.CommAlgCat.restrictScalars f) ≫
        g.hodgePairRestrictScalars.whiskerLeft f.hodgePairRestrictScalarsSqZeroExtIso.inv) ≫
        Functor.whiskerRight (f.hodgePairRestrictScalarsComp g).inv sqZeroExt =
      sqZeroExt.whiskerLeft (f.commAlgCatRestrictScalarsComp.{u} g).inv ≫
        (g.comp f).hodgePairRestrictScalarsSqZeroExtIso.inv := by
  refine NatTrans.ext (funext fun X ↦ _root_.CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_))
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    _root_.CommAlgCat.hom_comp, AlgHom.comp_apply]
  rw [_root_.CommAlgCat.restrictScalarsMap_hom_apply,
    hodgePairRestrictScalarsSqZeroExtIso_inv_app_hom_apply,
    hodgePairRestrictScalarsSqZeroExtIso_inv_app_hom_apply,
    hodgePairRestrictScalarsSqZeroExtIso_inv_app_hom_apply,
    f.commAlgCatRestrictScalarsComp_inv_app_hom_apply g (sqZeroExt.obj X) z]
  exact HodgePair.sqZeroExt_map_hom_of_eq_id ((f.hodgePairRestrictScalarsComp g).inv.app X)
    (f.commAlgCatRestrictScalarsComp_inv_app_hom_apply g X.baseAlg)
    (f.hodgePairRestrictScalarsComp_inv_app_mod_apply g X) z

/-- Restricting scalars on Hodge pairs along an endomorphism equal to `RingHom.id k` is naturally
isomorphic to the identity functor. -/
noncomputable def hodgePairRestrictScalarsId (f : k →+* k) (hf : f = RingHom.id k) :
    f.hodgePairRestrictScalars ≅ 𝟭 (HodgePair.{u} k) :=
  NatIso.ofComponents
    (fun X ↦ HodgePair.isoOfBaseAlgIso
      ((f.commAlgCatRestrictScalarsId.{u} hf).app X.baseAlg)
      (f.commAlgCatRestrictScalarsId_hom_app_hom_apply hf X.baseAlg)
      (f.commAlgCatRestrictScalarsId_inv_app_hom_apply hf X.baseAlg))
    fun g ↦ hom_ext ((f.commAlgCatRestrictScalarsId.{u} hf).hom.naturality g.alg)
      fun _ ↦ rfl

/-- The algebra component of `(f.hodgePairRestrictScalarsId hf).hom.app X` is
`(f.commAlgCatRestrictScalarsId hf).hom.app X.baseAlg`. -/
@[simp]
theorem hodgePairRestrictScalarsId_hom_app_alg (f : k →+* k) (hf : f = RingHom.id k)
    (X : HodgePair.{u} k) :
    ((f.hodgePairRestrictScalarsId hf).hom.app X).alg =
      (f.commAlgCatRestrictScalarsId.{u} hf).hom.app X.baseAlg :=
  (rfl)

/-- The module component of `(f.hodgePairRestrictScalarsId hf).hom.app X` acts as the identity. -/
@[simp]
theorem hodgePairRestrictScalarsId_hom_app_mod_apply (f : k →+* k) (hf : f = RingHom.id k)
    (X : HodgePair.{u} k) (v : X.Index → X.baseAlg) :
    ((f.hodgePairRestrictScalarsId hf).hom.app X).mod v = v :=
  (rfl)

/-- The algebra component of `(f.hodgePairRestrictScalarsId hf).inv.app X` is
`(f.commAlgCatRestrictScalarsId hf).inv.app X.baseAlg`. -/
@[simp]
theorem hodgePairRestrictScalarsId_inv_app_alg (f : k →+* k) (hf : f = RingHom.id k)
    (X : HodgePair.{u} k) :
    ((f.hodgePairRestrictScalarsId hf).inv.app X).alg =
      (f.commAlgCatRestrictScalarsId.{u} hf).inv.app X.baseAlg :=
  (rfl)

/-- The module component of `(f.hodgePairRestrictScalarsId hf).inv.app X` acts as the identity. -/
@[simp]
theorem hodgePairRestrictScalarsId_inv_app_mod_apply (f : k →+* k) (hf : f = RingHom.id k)
    (X : HodgePair.{u} k) (v : X.Index → X.baseAlg) :
    ((f.hodgePairRestrictScalarsId hf).inv.app X).mod v = v :=
  (rfl)

/-- Coherence of `hodgePairRestrictScalarsExteriorAddCommGrpIso` with
`hodgePairRestrictScalarsId`. -/
theorem whiskerRight_hodgePairRestrictScalarsId_exteriorAddCommGrp (f : k →+* k)
    (hf : f = RingHom.id k) :
    Functor.whiskerRight (f.hodgePairRestrictScalarsId hf).hom (exteriorAddCommGrp (k := k)) =
      f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom := by
  refine NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun y ↦ ?_))
  simp only [Functor.whiskerRight_app]
  rw [hodgePairRestrictScalarsExteriorAddCommGrpIso_hom_app_apply]
  exact HodgePair.exteriorAddCommGrp_map_of_eq_id ((f.hodgePairRestrictScalarsId hf).hom.app X)
    (f.commAlgCatRestrictScalarsId_hom_app_hom_apply hf X.baseAlg)
    (f.hodgePairRestrictScalarsId_hom_app_mod_apply hf X) y

/-- Coherence of `hodgePairRestrictScalarsSqZeroExtIso` with `hodgePairRestrictScalarsId`. -/
theorem hodgePairRestrictScalarsSqZeroExtIso_inv_comp_hodgePairRestrictScalarsId (f : k →+* k)
    (hf : f = RingHom.id k) :
    f.hodgePairRestrictScalarsSqZeroExtIso.inv ≫
        Functor.whiskerRight (f.hodgePairRestrictScalarsId hf).hom sqZeroExt =
      sqZeroExt.whiskerLeft (f.commAlgCatRestrictScalarsId.{u} hf).hom := by
  refine NatTrans.ext (funext fun X ↦ _root_.CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_))
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    _root_.CommAlgCat.hom_comp, AlgHom.comp_apply,
    hodgePairRestrictScalarsSqZeroExtIso_inv_app_hom_apply]
  rw [f.commAlgCatRestrictScalarsId_hom_app_hom_apply hf (sqZeroExt.obj X) z]
  exact HodgePair.sqZeroExt_map_hom_of_eq_id ((f.hodgePairRestrictScalarsId hf).hom.app X)
    (f.commAlgCatRestrictScalarsId_hom_app_hom_apply hf X.baseAlg)
    (f.hodgePairRestrictScalarsId_hom_app_mod_apply hf X) z

end RingHom
