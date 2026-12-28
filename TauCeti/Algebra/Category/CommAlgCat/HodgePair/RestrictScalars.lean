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
  `exteriorAlg` (in `AlgCat`) and `exteriorAddCommGrp` (in `AddCommGrpCat`).
* `RingHom.whiskerLeft_hodgePairRestrictScalars_exteriorAction` and
  `RingHom.whiskerRight_scaleEnd_hodgePairRestrictScalars`: compatibility with `exteriorAction` and
  `scaleEnd`.
* `TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp_map_apply_eq_self`: a map of Hodge pairs that is
  the identity on both components induces the identity on `exteriorAddCommGrp`.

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
theorem exteriorAddCommGrp_map_apply_eq_self {k : Type u} [CommRing k]
    {R : Type u} [CommRing R] {alg₁ alg₂ : Algebra k R}
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    (φ : ({ baseAlg := @_root_.CommAlgCat.of k _ R _ alg₁, Index := ι } : HodgePair.{u} k) ⟶
      { baseAlg := @_root_.CommAlgCat.of k _ R _ alg₂, Index := ι })
    (halg : ∀ a : R, φ.alg.hom a = a) (hmod : ∀ v : ι → R, φ.mod v = v)
    (x : ExteriorAlgebra R (ι → R)) :
    exteriorAddCommGrp.map φ x = x := by
  rw [exteriorAddCommGrp_map_apply]
  have h : ExteriorAlgebra.semilinearMap φ.mod = RingHom.id _ :=
    ExteriorAlgebra.ringHom_ext
      (fun r ↦ (ExteriorAlgebra.semilinearMap_algebraMap _ r).trans (congrArg _ (halg r)))
      (fun v ↦ (ExteriorAlgebra.semilinearMap_ι _ v).trans (congrArg _ (hmod v)))
  exact RingHom.congr_fun h x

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

/-- Restricting scalars on Hodge pairs along a homomorphism `gf` equal to `g.comp f` is naturally
isomorphic to restricting along `g` and then along `f`. -/
noncomputable def hodgePairRestrictScalarsComp {L : Type u} [CommRing L] (g : k →+* L)
    (gf : E →+* L) (hgf : gf = g.comp f) :
    gf.hodgePairRestrictScalars ≅
      g.hodgePairRestrictScalars ⋙ f.hodgePairRestrictScalars :=
  NatIso.ofComponents
    (fun X ↦ HodgePair.isoOfBaseAlgIso
      ((f.commAlgCatRestrictScalarsComp.{u} g gf hgf).app X.baseAlg)
      (f.commAlgCatRestrictScalarsComp_hom_app_hom_apply g gf hgf X.baseAlg)
      (f.commAlgCatRestrictScalarsComp_inv_app_hom_apply g gf hgf X.baseAlg))
    fun h ↦ hom_ext ((f.commAlgCatRestrictScalarsComp.{u} g gf hgf).hom.naturality h.alg)
      fun _ ↦ rfl

/-- The algebra component of `(f.hodgePairRestrictScalarsComp g gf hgf).hom.app X` is
`(f.commAlgCatRestrictScalarsComp g gf hgf).hom.app X.baseAlg`. -/
@[simp]
theorem hodgePairRestrictScalarsComp_hom_app_alg {L : Type u} [CommRing L] (g : k →+* L)
    (gf : E →+* L) (hgf : gf = g.comp f) (X : HodgePair.{u} L) :
    ((f.hodgePairRestrictScalarsComp g gf hgf).hom.app X).alg =
      (f.commAlgCatRestrictScalarsComp.{u} g gf hgf).hom.app X.baseAlg :=
  (rfl)

/-- The module component of `(f.hodgePairRestrictScalarsComp g gf hgf).hom.app X` acts as the
identity. -/
theorem hodgePairRestrictScalarsComp_hom_app_mod_apply {L : Type u} [CommRing L]
    (g : k →+* L) (gf : E →+* L) (hgf : gf = g.comp f) (X : HodgePair.{u} L)
    (v : X.Index → X.baseAlg) :
    ((f.hodgePairRestrictScalarsComp g gf hgf).hom.app X).mod v = v :=
  (rfl)

/-- The algebra component of `(f.hodgePairRestrictScalarsComp g gf hgf).inv.app X` is
`(f.commAlgCatRestrictScalarsComp g gf hgf).inv.app X.baseAlg`. -/
@[simp]
theorem hodgePairRestrictScalarsComp_inv_app_alg {L : Type u} [CommRing L] (g : k →+* L)
    (gf : E →+* L) (hgf : gf = g.comp f) (X : HodgePair.{u} L) :
    ((f.hodgePairRestrictScalarsComp g gf hgf).inv.app X).alg =
      (f.commAlgCatRestrictScalarsComp.{u} g gf hgf).inv.app X.baseAlg :=
  (rfl)

/-- The module component of `(f.hodgePairRestrictScalarsComp g gf hgf).inv.app X` acts as the
identity. -/
theorem hodgePairRestrictScalarsComp_inv_app_mod_apply {L : Type u} [CommRing L]
    (g : k →+* L) (gf : E →+* L) (hgf : gf = g.comp f) (X : HodgePair.{u} L)
    (v : X.Index → X.baseAlg) :
    ((f.hodgePairRestrictScalarsComp g gf hgf).inv.app X).mod v = v :=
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
          -- Both carriers are definitionally `TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg)`,
          -- so `RingEquiv.refl _` is the identity and we rewrite via `algebraMap_eq_inl'`.
          (RingEquiv.refl _) fun r ↦
            (TrivSqZeroExt.algebraMap_eq_inl' (S := E)
              (R := _root_.CommAlgCat.restrictScalarsObj f X.baseAlg)
              (M := X.Index → _root_.CommAlgCat.restrictScalarsObj f X.baseAlg) r).trans <| by
              rw [_root_.CommAlgCat.algebraMap_restrictScalarsObj]
              exact ((_root_.CommAlgCat.algebraMap_restrictScalarsObj f (sqZeroExt.obj X) r).trans
                (TrivSqZeroExt.algebraMap_eq_inl' (S := k) (R := X.baseAlg)
                  (M := X.Index → X.baseAlg) (f r))).symm)
    fun g ↦ _root_.CommAlgCat.hom_ext (AlgHom.ext fun z ↦ by
      simp only [_root_.CommAlgCat.hom_comp, AlgHom.comp_apply, Functor.comp_map]
      refine (sqZeroExt_map_hom_apply (f.hodgePairRestrictScalars.map g) z).trans ?_
      simp only [hodgePairRestrictScalars_map_alg, hodgePairRestrictScalars_map_mod]
      exact ((_root_.CommAlgCat.restrictScalarsMap_hom_apply f (sqZeroExt.map g) z).trans
        (sqZeroExt_map_hom_apply g z)).symm)

/-- The forward component of `f.hodgePairRestrictScalarsSqZeroExtIso` acts as the identity on
elements. -/
theorem hodgePairRestrictScalarsSqZeroExtIso_hom_app_hom_apply (X : HodgePair.{u} k)
    (z : (f.hodgePairRestrictScalars ⋙ sqZeroExt).obj X) :
    (f.hodgePairRestrictScalarsSqZeroExtIso.hom.app X).hom z = z :=
  (rfl)

/-- The inverse component of `f.hodgePairRestrictScalarsSqZeroExtIso` acts as the identity on
elements. -/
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
        -- Both carriers are definitionally `ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)`,
        -- so `RingEquiv.refl _` is the identity and we rewrite via `IsScalarTower`.
        (RingEquiv.refl _) fun r ↦
          (IsScalarTower.algebraMap_apply E (_root_.CommAlgCat.restrictScalarsObj f X.baseAlg)
            (ExteriorAlgebra (_root_.CommAlgCat.restrictScalarsObj f X.baseAlg)
              (X.Index → _root_.CommAlgCat.restrictScalarsObj f X.baseAlg)) r).trans <| by
            rw [_root_.CommAlgCat.algebraMap_restrictScalarsObj]
            exact ((Algebra.compHom_algebraMap_apply (↥(exteriorAlg.obj X)) f r).trans
              (IsScalarTower.algebraMap_apply k X.baseAlg
                (ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) (f r))).symm).toAlgebraIso)
    fun g ↦ AlgCat.hom_ext _ (AlgHom.ext fun x ↦ by
      simp only [AlgCat.hom_comp, AlgHom.comp_apply, Functor.comp_map, AlgCat.restrictScalars_map]
      refine (exteriorAlg_map_hom_apply (f.hodgePairRestrictScalars.map g) x).trans ?_
      rw [hodgePairRestrictScalars_map_mod]
      exact (exteriorAlg_map_hom_apply g x).symm)

/-- The forward component of `f.hodgePairRestrictScalarsExteriorAlgIso` acts as the identity on
elements. -/
theorem hodgePairRestrictScalarsExteriorAlgIso_hom_app_hom_apply (X : HodgePair.{u} k)
    (x : (f.hodgePairRestrictScalars ⋙ exteriorAlg).obj X) :
    (f.hodgePairRestrictScalarsExteriorAlgIso.hom.app X).hom x = x :=
  (rfl)

/-- The inverse component of `f.hodgePairRestrictScalarsExteriorAlgIso` acts as the identity on
elements. -/
theorem hodgePairRestrictScalarsExteriorAlgIso_inv_app_hom_apply (X : HodgePair.{u} k)
    (x : (exteriorAlg ⋙ AlgCat.restrictScalars.{u} f).obj X) :
    (f.hodgePairRestrictScalarsExteriorAlgIso.inv.app X).hom x = x :=
  (rfl)

/-- Restriction of scalars preserves the exterior-algebra coefficient functor in `AddCommGrpCat`,
obtained by whiskering `f.hodgePairRestrictScalarsExteriorAlgIso` by the forgetful functor to
`AddCommGrpCat`. -/
noncomputable def hodgePairRestrictScalarsExteriorAddCommGrpIso :
    f.hodgePairRestrictScalars ⋙ exteriorAddCommGrp ≅ exteriorAddCommGrp :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight f.hodgePairRestrictScalarsExteriorAlgIso
      (forget₂ (AlgCat.{u} E) (ModuleCat.{u} E) ⋙
        forget₂ (ModuleCat.{u} E) AddCommGrpCat.{u}) ≪≫
    Functor.associator _ _ _

/-- The forward component of `f.hodgePairRestrictScalarsExteriorAddCommGrpIso` is the underlying
additive map of `f.hodgePairRestrictScalarsExteriorAlgIso.hom`. -/
theorem hodgePairRestrictScalarsExteriorAddCommGrpIso_hom_app (X : HodgePair.{u} k) :
    f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom.app X =
      (forget₂ (AlgCat.{u} E) (ModuleCat.{u} E) ⋙
        forget₂ (ModuleCat.{u} E) AddCommGrpCat.{u}).map
          (f.hodgePairRestrictScalarsExteriorAlgIso.hom.app X) :=
  -- The outer associators have identity components on objects; the target is defeq to
  -- `exteriorAddCommGrp.obj X`.
  (Category.id_comp _).trans (Category.comp_id _)

/-- The inverse component of `f.hodgePairRestrictScalarsExteriorAddCommGrpIso` is the underlying
additive map of `f.hodgePairRestrictScalarsExteriorAlgIso.inv`. -/
theorem hodgePairRestrictScalarsExteriorAddCommGrpIso_inv_app (X : HodgePair.{u} k) :
    f.hodgePairRestrictScalarsExteriorAddCommGrpIso.inv.app X =
      (forget₂ (AlgCat.{u} E) (ModuleCat.{u} E) ⋙
        forget₂ (ModuleCat.{u} E) AddCommGrpCat.{u}).map
          (f.hodgePairRestrictScalarsExteriorAlgIso.inv.app X) :=
  -- The outer associators have identity components on objects; the source is defeq to
  -- `exteriorAddCommGrp.obj X`.
  (Category.comp_id _).trans (Category.id_comp _)

/-- The forward component of `f.hodgePairRestrictScalarsExteriorAddCommGrpIso` acts as the identity
on elements. -/
theorem hodgePairRestrictScalarsExteriorAddCommGrpIso_hom_app_apply (X : HodgePair.{u} k)
    (x : (f.hodgePairRestrictScalars ⋙ exteriorAddCommGrp).obj X) :
    (f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom.app X) x = x := by
  rw [hodgePairRestrictScalarsExteriorAddCommGrpIso_hom_app]
  simp only [Functor.comp_map, AlgCat.forget₂_module_map, ModuleCat.forget₂_map,
    ModuleCat.hom_ofHom]
  exact f.hodgePairRestrictScalarsExteriorAlgIso_hom_app_hom_apply X x

/-- The inverse component of `f.hodgePairRestrictScalarsExteriorAddCommGrpIso` acts as the identity
on elements. -/
theorem hodgePairRestrictScalarsExteriorAddCommGrpIso_inv_app_apply (X : HodgePair.{u} k)
    (x : exteriorAddCommGrp.obj X) :
    (f.hodgePairRestrictScalarsExteriorAddCommGrpIso.inv.app X) x = x := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app f.hodgePairRestrictScalarsExteriorAddCommGrpIso.inv_hom_id X) x
  simp only [NatTrans.comp_app, NatTrans.id_app, ConcreteCategory.comp_apply,
    ConcreteCategory.id_apply, hodgePairRestrictScalarsExteriorAddCommGrpIso_hom_app_apply] at h
  exact h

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
  exact hmap.trans (Algebra.compHom_smul_def (↥(exteriorAlg.obj X)) f c x)

/-- Whiskering `scaleEnd (f c)` on the right by `f.hodgePairRestrictScalars` agrees with whiskering
`scaleEnd c` on the left by `f.hodgePairRestrictScalars`. -/
theorem whiskerRight_scaleEnd_hodgePairRestrictScalars (c : E) :
    Functor.whiskerRight (scaleEnd (f c)) f.hodgePairRestrictScalars =
      f.hodgePairRestrictScalars.whiskerLeft (scaleEnd c) := by
  refine NatTrans.ext (funext fun X ↦ hom_ext ?_ fun i ↦ ?_)
  · simp only [Functor.whiskerRight_app, Functor.whiskerLeft_app, hodgePairRestrictScalars_map_alg,
      scaleEnd_app_alg]
    exact (_root_.CommAlgCat.restrictScalars f).map_id X.baseAlg
  · -- `hodgePairRestrictScalars` preserves `Index` and the carrier of `baseAlg` definitionally,
    -- so both sides act on `X.Index → X.baseAlg`.
    refine (scaleEnd_app_mod_apply (f c) X (Pi.single i 1)).trans ?_
    refine (congrArg (· • Pi.single (M := fun _ : X.Index ↦ X.baseAlg) i 1)
      (_root_.CommAlgCat.algebraMap_restrictScalarsObj f X.baseAlg c).symm).trans ?_
    exact (scaleEnd_app_mod_apply c (f.hodgePairRestrictScalars.obj X) (Pi.single i 1)).symm

/-- Coherence of `hodgePairRestrictScalarsExteriorAddCommGrpIso` with
`hodgePairRestrictScalarsComp`. -/
theorem whiskerRight_hodgePairRestrictScalarsComp_exteriorAddCommGrp {L : Type u} [CommRing L]
    (g : k →+* L) (gf : E →+* L) (hgf : gf = g.comp f) :
    Functor.whiskerRight (f.hodgePairRestrictScalarsComp g gf hgf).inv
        (exteriorAddCommGrp (k := E)) ≫
        gf.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom =
      g.hodgePairRestrictScalars.whiskerLeft f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom ≫
        g.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom := by
  refine NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun y ↦ ?_))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  rw [hodgePairRestrictScalarsExteriorAddCommGrpIso_hom_app_apply,
    hodgePairRestrictScalarsExteriorAddCommGrpIso_hom_app_apply,
    hodgePairRestrictScalarsExteriorAddCommGrpIso_hom_app_apply]
  exact HodgePair.exteriorAddCommGrp_map_apply_eq_self
    ((f.hodgePairRestrictScalarsComp g gf hgf).inv.app X)
    (f.commAlgCatRestrictScalarsComp_inv_app_hom_apply g gf hgf X.baseAlg)
    (f.hodgePairRestrictScalarsComp_inv_app_mod_apply g gf hgf X) y

/-- Coherence of `hodgePairRestrictScalarsSqZeroExtIso` with `hodgePairRestrictScalarsComp`. -/
theorem hodgePairRestrictScalarsSqZeroExtIso_inv_comp_hodgePairRestrictScalarsComp
    {L : Type u} [CommRing L] (g : k →+* L) (gf : E →+* L) (hgf : gf = g.comp f) :
    (Functor.whiskerRight g.hodgePairRestrictScalarsSqZeroExtIso.inv
        (_root_.CommAlgCat.restrictScalars f) ≫
        g.hodgePairRestrictScalars.whiskerLeft f.hodgePairRestrictScalarsSqZeroExtIso.inv) ≫
        Functor.whiskerRight (f.hodgePairRestrictScalarsComp g gf hgf).inv sqZeroExt =
      sqZeroExt.whiskerLeft (f.commAlgCatRestrictScalarsComp.{u} g gf hgf).inv ≫
        gf.hodgePairRestrictScalarsSqZeroExtIso.inv := by
  refine NatTrans.ext (funext fun X ↦ _root_.CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_))
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    _root_.CommAlgCat.hom_comp, AlgHom.comp_apply]
  rw [_root_.CommAlgCat.restrictScalarsMap_hom_apply,
    hodgePairRestrictScalarsSqZeroExtIso_inv_app_hom_apply,
    hodgePairRestrictScalarsSqZeroExtIso_inv_app_hom_apply,
    hodgePairRestrictScalarsSqZeroExtIso_inv_app_hom_apply,
    f.commAlgCatRestrictScalarsComp_inv_app_hom_apply g gf hgf (sqZeroExt.obj X) z]
  exact HodgePair.sqZeroExt_map_hom_of_eq_id ((f.hodgePairRestrictScalarsComp g gf hgf).inv.app X)
    (f.commAlgCatRestrictScalarsComp_inv_app_hom_apply g gf hgf X.baseAlg)
    (f.hodgePairRestrictScalarsComp_inv_app_mod_apply g gf hgf X) z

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
  exact HodgePair.exteriorAddCommGrp_map_apply_eq_self ((f.hodgePairRestrictScalarsId hf).hom.app X)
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
