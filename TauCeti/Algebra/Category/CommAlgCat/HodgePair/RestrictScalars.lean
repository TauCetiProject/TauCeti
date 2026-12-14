/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.HodgePair.Basic
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars

/-!
# Restriction of scalars on Hodge pairs

Given a homomorphism of commutative rings `f : E →+* k`, restriction of scalars turns every Hodge
pair `(A, A^ι)` over `k` into a Hodge pair over `E`, defining a functor
`TauCeti.CommAlgCat.HodgePair.restrictScalars f : HodgePair k ⥤ HodgePair E` with identity and
composition isomorphisms (`restrictScalarsId`, `restrictScalarsComp`), natural isomorphisms
intertwining square-zero extensions (`restrictScalarsSqZeroExtIso f`) and the exterior algebra
functor (`restrictScalarsExteriorAlgIso f`, forgetting to `restrictScalarsExteriorAddCommGrpIso f`),
and compatibility with `exteriorAction` and `scaleEnd`.

## Main definitions and results

* `TauCeti.CommAlgCat.HodgePair.restrictScalars`: restriction-of-scalars functor
  `HodgePair k ⥤ HodgePair E` along `f : E →+* k`, with `@[simp]` characterizing lemmas
  `restrictScalars_obj_baseAlg`, `restrictScalars_obj_Index`, `restrictScalars_map_alg`, and
  `restrictScalars_map_mod`.
* `TauCeti.CommAlgCat.HodgePair.restrictScalarsId` and
  `TauCeti.CommAlgCat.HodgePair.restrictScalarsComp`: identity and composition natural
  isomorphisms for `restrictScalars`.
* `TauCeti.CommAlgCat.HodgePair.restrictScalarsSqZeroExtIso`: natural isomorphism
  `restrictScalars f ⋙ sqZeroExt ≅ sqZeroExt ⋙ CommAlgCat.restrictScalars f`.
* `TauCeti.CommAlgCat.HodgePair.restrictScalarsExteriorAlgIso` and
  `TauCeti.CommAlgCat.HodgePair.restrictScalarsExteriorAddCommGrpIso`: natural isomorphisms
  intertwining `exteriorAlg` (in `AlgCat`) and `exteriorAddCommGrp` (in `AddCommGrpCat`), together
  with `restrictScalarsExteriorAddCommGrpIso_eq` and `algCatRestrictScalarsForgetAddCommGrpIso`.
* `TauCeti.CommAlgCat.HodgePair.whiskerLeft_restrictScalars_exteriorAction` and
  `TauCeti.CommAlgCat.HodgePair.whiskerRight_scaleEnd_restrictScalars`: compatibility with
  `exteriorAction` and `scaleEnd`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/Hodge/Site.lean` (`New.Variety.HodgeTest.baseComparison`), generalized from an
`E`-algebra `k` in universe `0` to an arbitrary ring homomorphism `f : E →+* k` in any universe.
-/

public section

open CategoryTheory TauCeti.CommAlgCat

universe u

namespace TauCeti.CommAlgCat.HodgePair

variable {E k : Type u} [CommRing E] [CommRing k] (f : E →+* k)

/-- Restriction of scalars on Hodge pairs along a ring homomorphism `f : E →+* k`. -/
@[expose] noncomputable def restrictScalars : HodgePair.{u} k ⥤ HodgePair.{u} E where
  obj X :=
    { baseAlg := _root_.CommAlgCat.restrictScalarsObj f X.baseAlg
      Index := X.Index }
  map g :=
    { alg := _root_.CommAlgCat.restrictScalarsMap f g.alg
      mod := g.mod }
  map_id X := hom_ext ((_root_.CommAlgCat.restrictScalars f).map_id X.baseAlg) fun _ ↦ rfl
  map_comp g h := hom_ext ((_root_.CommAlgCat.restrictScalars f).map_comp g.alg h.alg) fun _ ↦ rfl

/-- The underlying algebra of `(restrictScalars f).obj X` is `restrictScalarsObj f X.baseAlg`. -/
@[simp]
theorem restrictScalars_obj_baseAlg (X : HodgePair.{u} k) :
    ((restrictScalars f).obj X).baseAlg = _root_.CommAlgCat.restrictScalarsObj f X.baseAlg :=
  (rfl)

/-- The index type of `(restrictScalars f).obj X` is `X.Index`. -/
@[simp]
theorem restrictScalars_obj_Index (X : HodgePair.{u} k) :
    ((restrictScalars f).obj X).Index = X.Index :=
  (rfl)

/-- The algebra component of `(restrictScalars f).map g` is `restrictScalarsMap f g.alg`. -/
@[simp]
theorem restrictScalars_map_alg {X Y : HodgePair.{u} k} (g : X ⟶ Y) :
    ((restrictScalars f).map g).alg = _root_.CommAlgCat.restrictScalarsMap f g.alg :=
  (rfl)

/-- The module-index component of `(restrictScalars f).map g` is `g.mod`. -/
@[simp]
theorem restrictScalars_map_mod {X Y : HodgePair.{u} k} (g : X ⟶ Y) :
    ((restrictScalars f).map g).mod = g.mod :=
  (rfl)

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

/-- Restricting scalars on Hodge pairs along `RingHom.id k` is naturally isomorphic to the
identity functor. -/
noncomputable def restrictScalarsId (k : Type u) [CommRing k] :
    restrictScalars (RingHom.id k) ≅ 𝟭 (HodgePair.{u} k) :=
  NatIso.ofComponents
    (fun X ↦ isoOfBaseAlgIso
      ((TauCeti.CommAlgCat.restrictScalarsId.{u} k).app X.baseAlg)
      (TauCeti.CommAlgCat.restrictScalarsId_hom_app_hom_apply k X.baseAlg)
      (TauCeti.CommAlgCat.restrictScalarsId_inv_app_hom_apply k X.baseAlg))
    fun g ↦ hom_ext ((TauCeti.CommAlgCat.restrictScalarsId.{u} k).hom.naturality g.alg)
      fun _ ↦ rfl

/-- Restricting scalars on Hodge pairs along `g.comp f` is naturally isomorphic to restricting
along `g` and then along `f`. -/
noncomputable def restrictScalarsComp {L : Type u} [CommRing L] (f : E →+* k) (g : k →+* L) :
    restrictScalars (g.comp f) ≅ restrictScalars g ⋙ restrictScalars f :=
  NatIso.ofComponents
    (fun X ↦ isoOfBaseAlgIso
      ((TauCeti.CommAlgCat.restrictScalarsComp.{u} f g).app X.baseAlg)
      (TauCeti.CommAlgCat.restrictScalarsComp_hom_app_hom_apply f g X.baseAlg)
      (TauCeti.CommAlgCat.restrictScalarsComp_inv_app_hom_apply f g X.baseAlg))
    fun h ↦ hom_ext ((TauCeti.CommAlgCat.restrictScalarsComp.{u} f g).hom.naturality h.alg)
      fun _ ↦ rfl

/-- The square-zero extension of a restricted Hodge pair is naturally isomorphic to the restriction
of scalars of the square-zero extension. -/
noncomputable def restrictScalarsSqZeroExtIso :
    restrictScalars f ⋙ sqZeroExt ≅ sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f :=
  NatIso.ofComponents
    (fun X ↦
      _root_.CommAlgCat.isoMk <|
        AlgEquiv.ofCommutes (R := E)
          (A₁ := (restrictScalars f ⋙ sqZeroExt).obj X)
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
      have h1 := sqZeroExt_map_hom_apply ((restrictScalars f).map g) z
      have h2 := sqZeroExt_map_hom_apply g z
      have h3 := _root_.CommAlgCat.restrictScalarsMap_hom_apply f (sqZeroExt.map g) z
      exact h1.trans (by
        simp only [restrictScalars_map_alg, restrictScalars_map_mod]
        rw [_root_.CommAlgCat.restrictScalarsMap_hom_apply]
        exact (h3.trans h2).symm))

/-- The forward component of `restrictScalarsSqZeroExtIso f` acts as the identity on elements. -/
@[simp]
theorem restrictScalarsSqZeroExtIso_hom_app_hom_apply (X : HodgePair.{u} k)
    (z : (restrictScalars f ⋙ sqZeroExt).obj X) :
    ((restrictScalarsSqZeroExtIso f).hom.app X).hom z = z :=
  (rfl)

/-- The inverse component of `restrictScalarsSqZeroExtIso f` acts as the identity on elements. -/
@[simp]
theorem restrictScalarsSqZeroExtIso_inv_app_hom_apply (X : HodgePair.{u} k)
    (z : (sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f).obj X) :
    ((restrictScalarsSqZeroExtIso f).inv.app X).hom z = z :=
  (rfl)

/-- Applying a morphism restricted via `AlgCat.restrictScalars f` agrees with applying the original
morphism. -/
private theorem algCatRestrictScalars_map_hom_apply {A B : AlgCat.{u} k} (φ : A ⟶ B) (x : A) :
    ((AlgCat.restrictScalars.{u} f).map φ).hom x = φ.hom x :=
  (rfl)

/-- Scalar multiplication on `(AlgCat.restrictScalars f).obj A` acts via `f`. -/
private theorem algCatRestrictScalars_smul (A : AlgCat.{u} k) (c : E) (y : A) :
    @SMul.smul E ((AlgCat.restrictScalars.{u} f).obj A) _ c y = f c • y :=
  rfl

/-- Restriction of scalars intertwines the exterior-algebra functor `exteriorAlg` in `AlgCat`. -/
noncomputable def restrictScalarsExteriorAlgIso :
    restrictScalars f ⋙ exteriorAlg ≅ exteriorAlg ⋙ AlgCat.restrictScalars.{u} f :=
  NatIso.ofComponents
    (fun X ↦
      (@AlgEquiv.ofCommutes E (exteriorAlg.obj ((restrictScalars f).obj X))
        ((AlgCat.restrictScalars.{u} f).obj (exteriorAlg.obj X)) _ _ _
        (exteriorAlg.obj ((restrictScalars f).obj X)).isAlgebra
        ((AlgCat.restrictScalars.{u} f).obj (exteriorAlg.obj X)).isAlgebra
        (RingEquiv.refl _) fun r ↦ by
          have h1 := IsScalarTower.algebraMap_apply E
            (_root_.CommAlgCat.restrictScalarsObj f X.baseAlg)
            (ExteriorAlgebra (_root_.CommAlgCat.restrictScalarsObj f X.baseAlg)
              (X.Index → _root_.CommAlgCat.restrictScalarsObj f X.baseAlg)) r
          have h2 := IsScalarTower.algebraMap_apply k X.baseAlg
            (ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) (f r)
          have h3 := _root_.CommAlgCat.algebraMap_restrictScalarsObj f X.baseAlg r
          have h4 : algebraMap E ((AlgCat.restrictScalars.{u} f).obj (exteriorAlg.obj X)) r =
              algebraMap k (exteriorAlg.obj X) (f r) := rfl
          exact h1.trans ((congrArg (algebraMap X.baseAlg _) h3).trans
            (h2.symm.trans h4.symm))).toAlgebraIso)
    fun g ↦ AlgCat.hom_ext _ (AlgHom.ext fun x ↦ by
      simp only [AlgCat.hom_comp, AlgHom.comp_apply, Functor.comp_map]
      have h1 := exteriorAlg_map_hom_apply ((restrictScalars f).map g) x
      have h2 := exteriorAlg_map_hom_apply g x
      have h3 := algCatRestrictScalars_map_hom_apply f (exteriorAlg.map g) x
      exact h1.trans (by rw [restrictScalars_map_mod]; exact (h3.trans h2).symm))

/-- The forward component of `restrictScalarsExteriorAlgIso f` acts as the identity on elements. -/
@[simp]
theorem restrictScalarsExteriorAlgIso_hom_app_hom_apply (X : HodgePair.{u} k)
    (x : (restrictScalars f ⋙ exteriorAlg).obj X) :
    ((restrictScalarsExteriorAlgIso f).hom.app X).hom x = x :=
  (rfl)

/-- The inverse component of `restrictScalarsExteriorAlgIso f` acts as the identity on elements. -/
@[simp]
theorem restrictScalarsExteriorAlgIso_inv_app_hom_apply (X : HodgePair.{u} k)
    (x : (exteriorAlg ⋙ AlgCat.restrictScalars.{u} f).obj X) :
    ((restrictScalarsExteriorAlgIso f).inv.app X).hom x = x :=
  (rfl)

/-- Restricting scalars on `AlgCat` does not change the underlying additive commutative group. -/
noncomputable def algCatRestrictScalarsForgetAddCommGrpIso :
    AlgCat.restrictScalars.{u} f ⋙
        (forget₂ (AlgCat.{u} E) (ModuleCat.{u} E) ⋙
          forget₂ (ModuleCat.{u} E) AddCommGrpCat.{u}) ≅
      forget₂ (AlgCat.{u} k) (ModuleCat.{u} k) ⋙
        forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u} :=
  NatIso.ofComponents
    (fun A ↦ (AddEquiv.refl A).toAddCommGrpIso)
    fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl)

/-- The forward component of `algCatRestrictScalarsForgetAddCommGrpIso f` acts as the identity. -/
@[simp]
theorem algCatRestrictScalarsForgetAddCommGrpIso_hom_app_apply (A : AlgCat.{u} k) (x : A) :
    ((algCatRestrictScalarsForgetAddCommGrpIso f).hom.app A) x = x :=
  (rfl)

/-- The inverse component of `algCatRestrictScalarsForgetAddCommGrpIso f` acts as the identity. -/
@[simp]
theorem algCatRestrictScalarsForgetAddCommGrpIso_inv_app_apply (A : AlgCat.{u} k) (x : A) :
    ((algCatRestrictScalarsForgetAddCommGrpIso f).inv.app A) x = x :=
  (rfl)

/-- Restriction of scalars preserves the exterior-algebra coefficient functor in `AddCommGrpCat`,
obtained by whiskering `restrictScalarsExteriorAlgIso f` by the forgetful functor to `AddCommGrpCat`
and composing with `algCatRestrictScalarsForgetAddCommGrpIso f`. -/
noncomputable def restrictScalarsExteriorAddCommGrpIso :
    restrictScalars f ⋙ exteriorAddCommGrp ≅ exteriorAddCommGrp :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (restrictScalarsExteriorAlgIso f)
      (forget₂ (AlgCat.{u} E) (ModuleCat.{u} E) ⋙
        forget₂ (ModuleCat.{u} E) AddCommGrpCat.{u}) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft exteriorAlg (algCatRestrictScalarsForgetAddCommGrpIso f)

/-- Defining equation identifying `restrictScalarsExteriorAddCommGrpIso f` with the whiskering of
`restrictScalarsExteriorAlgIso f` by the forgetful functor to `AddCommGrpCat`. -/
theorem restrictScalarsExteriorAddCommGrpIso_eq :
    restrictScalarsExteriorAddCommGrpIso f =
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (restrictScalarsExteriorAlgIso f)
          (forget₂ (AlgCat.{u} E) (ModuleCat.{u} E) ⋙
            forget₂ (ModuleCat.{u} E) AddCommGrpCat.{u}) ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft exteriorAlg (algCatRestrictScalarsForgetAddCommGrpIso f) := by
  rfl

/-- The forward component of `restrictScalarsExteriorAddCommGrpIso f` acts as the identity on
elements. -/
@[simp]
theorem restrictScalarsExteriorAddCommGrpIso_hom_app_apply (X : HodgePair.{u} k)
    (x : (restrictScalars f ⋙ exteriorAddCommGrp).obj X) :
    ((restrictScalarsExteriorAddCommGrpIso f).hom.app X) x = x := by
  simp only [restrictScalarsExteriorAddCommGrpIso_eq, Iso.trans_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply, Functor.associator_hom_app, Iso.symm_hom,
    Functor.associator_inv_app, Category.id_comp, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
  exact restrictScalarsExteriorAlgIso_hom_app_hom_apply f X x

/-- The inverse component of `restrictScalarsExteriorAddCommGrpIso f` acts as the identity on
elements. -/
@[simp]
theorem restrictScalarsExteriorAddCommGrpIso_inv_app_apply (X : HodgePair.{u} k)
    (x : exteriorAddCommGrp.obj X) :
    ((restrictScalarsExteriorAddCommGrpIso f).inv.app X) x = x := by
  simp only [restrictScalarsExteriorAddCommGrpIso_eq, Iso.trans_inv, NatTrans.comp_app,
    ConcreteCategory.comp_apply, Functor.associator_hom_app, Iso.symm_inv,
    Functor.associator_inv_app, Category.comp_id, Functor.isoWhiskerRight_inv,
    Functor.whiskerRight_app, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app]
  rw [algCatRestrictScalarsForgetAddCommGrpIso_inv_app_apply]
  exact restrictScalarsExteriorAlgIso_inv_app_hom_apply f X x

/-- Whiskering `exteriorAction c` on the left by `restrictScalars f` intertwines with
`exteriorAction (f c)` via `restrictScalarsExteriorAddCommGrpIso f`. -/
theorem whiskerLeft_restrictScalars_exteriorAction (c : E) :
    (restrictScalars f).whiskerLeft (exteriorAction (k := E) c).asHom ≫
        (restrictScalarsExteriorAddCommGrpIso f).hom =
      (restrictScalarsExteriorAddCommGrpIso f).hom ≫ (exteriorAction (k := k) (f c)).asHom := by
  refine NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerLeft_app,
    exteriorAction]
  rw [Functor.moduleScalarAction_app_apply, Functor.moduleScalarAction_app_apply]
  rw [restrictScalarsExteriorAddCommGrpIso_hom_app_apply,
    restrictScalarsExteriorAddCommGrpIso_hom_app_apply]
  have hmap := ((restrictScalarsExteriorAlgIso f).hom.app X).hom.toLinearMap.map_smul c x
  simp only [AlgHom.toLinearMap_apply, restrictScalarsExteriorAlgIso_hom_app_hom_apply] at hmap
  exact hmap.trans (algCatRestrictScalars_smul f (exteriorAlg.obj X) c x)

/-- Whiskering `scaleEnd (f c)` on the right by `restrictScalars f` agrees with whiskering
`scaleEnd c` on the left by `restrictScalars f`. -/
theorem whiskerRight_scaleEnd_restrictScalars (c : E) :
    Functor.whiskerRight (scaleEnd (f c)) (restrictScalars f) =
      (restrictScalars f).whiskerLeft (scaleEnd c) := by
  refine NatTrans.ext (funext fun X ↦ hom_ext ?_ fun i ↦ ?_)
  · simp only [Functor.whiskerRight_app, Functor.whiskerLeft_app, restrictScalars_map_alg,
      scaleEnd_app_alg]
    exact (_root_.CommAlgCat.restrictScalars f).map_id X.baseAlg
  · simp only [Functor.whiskerRight_app, Functor.whiskerLeft_app, restrictScalars_map_mod]
    have h1 := scaleEnd_app_mod_apply (f c) X (Pi.single i 1)
    have h2 := scaleEnd_app_mod_apply c ((restrictScalars f).obj X) (Pi.single i 1)
    have h3 := _root_.CommAlgCat.algebraMap_restrictScalarsObj f X.baseAlg c
    exact h1.trans ((congrArg (· • Pi.single i (1 : X.baseAlg)) h3.symm).trans h2.symm)

/-- The algebra component of `(restrictScalarsId k).hom.app X` is
`(TauCeti.CommAlgCat.restrictScalarsId k).hom.app X.baseAlg`. -/
@[simp]
theorem restrictScalarsId_hom_app_alg (k : Type u) [CommRing k] (X : HodgePair.{u} k) :
    ((restrictScalarsId k).hom.app X).alg =
      (TauCeti.CommAlgCat.restrictScalarsId.{u} k).hom.app X.baseAlg :=
  (rfl)

/-- The module component of `(restrictScalarsId k).hom.app X` acts as the identity. -/
@[simp]
theorem restrictScalarsId_hom_app_mod_apply (k : Type u) [CommRing k] (X : HodgePair.{u} k)
    (v : X.Index → X.baseAlg) :
    ((restrictScalarsId k).hom.app X).mod v = v :=
  (rfl)

/-- The algebra component of `(restrictScalarsId k).inv.app X` is
`(TauCeti.CommAlgCat.restrictScalarsId k).inv.app X.baseAlg`. -/
@[simp]
theorem restrictScalarsId_inv_app_alg (k : Type u) [CommRing k] (X : HodgePair.{u} k) :
    ((restrictScalarsId k).inv.app X).alg =
      (TauCeti.CommAlgCat.restrictScalarsId.{u} k).inv.app X.baseAlg :=
  (rfl)

/-- The module component of `(restrictScalarsId k).inv.app X` acts as the identity. -/
@[simp]
theorem restrictScalarsId_inv_app_mod_apply (k : Type u) [CommRing k] (X : HodgePair.{u} k)
    (v : X.Index → X.baseAlg) :
    ((restrictScalarsId k).inv.app X).mod v = v :=
  (rfl)

/-- The algebra component of `(restrictScalarsComp f g).hom.app X` is
`(TauCeti.CommAlgCat.restrictScalarsComp f g).hom.app X.baseAlg`. -/
@[simp]
theorem restrictScalarsComp_hom_app_alg {L : Type u} [CommRing L] (f : E →+* k) (g : k →+* L)
    (X : HodgePair.{u} L) :
    ((restrictScalarsComp f g).hom.app X).alg =
      (TauCeti.CommAlgCat.restrictScalarsComp.{u} f g).hom.app X.baseAlg :=
  (rfl)

/-- The module component of `(restrictScalarsComp f g).hom.app X` acts as the identity. -/
@[simp]
theorem restrictScalarsComp_hom_app_mod_apply {L : Type u} [CommRing L] (f : E →+* k)
    (g : k →+* L) (X : HodgePair.{u} L) (v : X.Index → X.baseAlg) :
    ((restrictScalarsComp f g).hom.app X).mod v = v :=
  (rfl)

/-- The algebra component of `(restrictScalarsComp f g).inv.app X` is
`(TauCeti.CommAlgCat.restrictScalarsComp f g).inv.app X.baseAlg`. -/
@[simp]
theorem restrictScalarsComp_inv_app_alg {L : Type u} [CommRing L] (f : E →+* k) (g : k →+* L)
    (X : HodgePair.{u} L) :
    ((restrictScalarsComp f g).inv.app X).alg =
      (TauCeti.CommAlgCat.restrictScalarsComp.{u} f g).inv.app X.baseAlg :=
  (rfl)

/-- The module component of `(restrictScalarsComp f g).inv.app X` acts as the identity. -/
@[simp]
theorem restrictScalarsComp_inv_app_mod_apply {L : Type u} [CommRing L] (f : E →+* k)
    (g : k →+* L) (X : HodgePair.{u} L) (v : X.Index → X.baseAlg) :
    ((restrictScalarsComp f g).inv.app X).mod v = v :=
  (rfl)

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
  · simp [halg]; rfl
  · simp [hmod]; rfl
  · simp [map_mul, ha, hb]; rfl
  · simp [map_add, ha, hb]; rfl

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

/-- Coherence of `restrictScalarsExteriorAddCommGrpIso` with `restrictScalarsId`. -/
theorem whiskerRight_restrictScalarsId_exteriorAddCommGrp (k : Type u) [CommRing k] :
    Functor.whiskerRight (restrictScalarsId k).hom (exteriorAddCommGrp (k := k)) =
      (restrictScalarsExteriorAddCommGrpIso (RingHom.id k)).hom := by
  refine NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun y ↦ ?_))
  simp only [Functor.whiskerRight_app]
  rw [restrictScalarsExteriorAddCommGrpIso_hom_app_apply]
  exact exteriorAddCommGrp_map_of_eq_id ((restrictScalarsId k).hom.app X)
    (TauCeti.CommAlgCat.restrictScalarsId_hom_app_hom_apply k X.baseAlg)
    (restrictScalarsId_hom_app_mod_apply k X) y

/-- Coherence of `restrictScalarsSqZeroExtIso` with `restrictScalarsId`. -/
theorem restrictScalarsSqZeroExtIso_inv_comp_whiskerRight_restrictScalarsId
    (k : Type u) [CommRing k] :
    (restrictScalarsSqZeroExtIso (RingHom.id k)).inv ≫
        Functor.whiskerRight (restrictScalarsId k).hom sqZeroExt =
      sqZeroExt.whiskerLeft (TauCeti.CommAlgCat.restrictScalarsId.{u} k).hom := by
  refine NatTrans.ext (funext fun X ↦ _root_.CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_))
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    _root_.CommAlgCat.hom_comp, AlgHom.comp_apply,
    restrictScalarsSqZeroExtIso_inv_app_hom_apply]
  rw [TauCeti.CommAlgCat.restrictScalarsId_hom_app_hom_apply k (sqZeroExt.obj X) z]
  exact sqZeroExt_map_hom_of_eq_id ((restrictScalarsId k).hom.app X)
    (TauCeti.CommAlgCat.restrictScalarsId_hom_app_hom_apply k X.baseAlg)
    (restrictScalarsId_hom_app_mod_apply k X) z

/-- Coherence of `restrictScalarsExteriorAddCommGrpIso` with `restrictScalarsComp`. -/
theorem whiskerRight_restrictScalarsComp_exteriorAddCommGrp {L : Type u} [CommRing L]
    (f : E →+* k) (g : k →+* L) :
    Functor.whiskerRight (restrictScalarsComp f g).inv (exteriorAddCommGrp (k := E)) ≫
        (restrictScalarsExteriorAddCommGrpIso (g.comp f)).hom =
      (restrictScalars g).whiskerLeft (restrictScalarsExteriorAddCommGrpIso f).hom ≫
        (restrictScalarsExteriorAddCommGrpIso g).hom := by
  refine NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun y ↦ ?_))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  rw [restrictScalarsExteriorAddCommGrpIso_hom_app_apply,
    restrictScalarsExteriorAddCommGrpIso_hom_app_apply,
    restrictScalarsExteriorAddCommGrpIso_hom_app_apply]
  exact exteriorAddCommGrp_map_of_eq_id ((restrictScalarsComp f g).inv.app X)
    (TauCeti.CommAlgCat.restrictScalarsComp_inv_app_hom_apply f g X.baseAlg)
    (restrictScalarsComp_inv_app_mod_apply f g X) y

/-- Coherence of `restrictScalarsSqZeroExtIso` with `restrictScalarsComp`. -/
theorem restrictScalarsSqZeroExtIso_inv_whiskerRight_comp_whiskerRight_restrictScalarsComp
    {L : Type u} [CommRing L] (f : E →+* k) (g : k →+* L) :
    (Functor.whiskerRight (restrictScalarsSqZeroExtIso g).inv
        (_root_.CommAlgCat.restrictScalars f) ≫
        (restrictScalars g).whiskerLeft (restrictScalarsSqZeroExtIso f).inv) ≫
        Functor.whiskerRight (restrictScalarsComp f g).inv sqZeroExt =
      sqZeroExt.whiskerLeft (TauCeti.CommAlgCat.restrictScalarsComp.{u} f g).inv ≫
        (restrictScalarsSqZeroExtIso (g.comp f)).inv := by
  refine NatTrans.ext (funext fun X ↦ _root_.CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_))
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    _root_.CommAlgCat.hom_comp, AlgHom.comp_apply]
  rw [_root_.CommAlgCat.restrictScalarsMap_hom_apply,
    restrictScalarsSqZeroExtIso_inv_app_hom_apply,
    restrictScalarsSqZeroExtIso_inv_app_hom_apply,
    restrictScalarsSqZeroExtIso_inv_app_hom_apply,
    TauCeti.CommAlgCat.restrictScalarsComp_inv_app_hom_apply f g (sqZeroExt.obj X) z]
  exact sqZeroExt_map_hom_of_eq_id ((restrictScalarsComp f g).inv.app X)
    (TauCeti.CommAlgCat.restrictScalarsComp_inv_app_hom_apply f g X.baseAlg)
    (restrictScalarsComp_inv_app_mod_apply f g X) z

end TauCeti.CommAlgCat.HodgePair
