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
composition isomorphisms (`restrictScalarsIdIso`, `restrictScalarsCompIso`), natural isomorphisms
intertwining square-zero extensions (`restrictScalarsSqZeroExtIso f`) and the exterior algebra
functor (`restrictScalarsExteriorAlgIso f`, forgetting to `restrictScalarsExteriorIso f`), and
compatibility with `exteriorAction` and `scaleEnd`.

## Main definitions and results

* `TauCeti.CommAlgCat.HodgePair.restrictScalars`: restriction-of-scalars functor
  `HodgePair k ⥤ HodgePair E` along `f : E →+* k`, with `@[simp]` characterizing lemmas
  `restrictScalars_obj_baseAlg`, `restrictScalars_obj_Index`, `restrictScalars_map_alg`, and
  `restrictScalars_map_mod`.
* `TauCeti.CommAlgCat.HodgePair.restrictScalarsIdIso` and
  `TauCeti.CommAlgCat.HodgePair.restrictScalarsCompIso`: identity and composition natural
  isomorphisms for `restrictScalars`.
* `TauCeti.CommAlgCat.HodgePair.restrictScalarsSqZeroExtIso`: natural isomorphism
  `restrictScalars f ⋙ sqZeroExt ≅ sqZeroExt ⋙ CommAlgCat.restrictScalars f`.
* `TauCeti.CommAlgCat.HodgePair.restrictScalarsExteriorAlgIso` and
  `TauCeti.CommAlgCat.HodgePair.restrictScalarsExteriorIso`: natural isomorphisms intertwining
  `exteriorAlg` (in `AlgCat`) and `exteriorAddCommGrp` (in `AddCommGrpCat`).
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

/-- Restricting scalars on Hodge pairs along `RingHom.id k` is naturally isomorphic to the
identity functor. -/
noncomputable def restrictScalarsIdIso (k : Type u) [CommRing k] :
    restrictScalars (RingHom.id k) ≅ 𝟭 (HodgePair.{u} k) :=
  NatIso.ofComponents
    (fun X ↦
      { hom :=
          { alg := (_root_.CommAlgCat.restrictScalarsIdIso.{u} k).hom.app X.baseAlg
            mod :=
              { toFun := id
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun r x ↦
                  congrArg (· • x)
                    (_root_.CommAlgCat.restrictScalarsIdIso_hom_app_hom_apply k
                      X.baseAlg r).symm } }
        inv :=
          { alg := (_root_.CommAlgCat.restrictScalarsIdIso.{u} k).inv.app X.baseAlg
            mod :=
              { toFun := id
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun r x ↦
                  congrArg (· • x)
                    (_root_.CommAlgCat.restrictScalarsIdIso_inv_app_hom_apply k
                      X.baseAlg r).symm } }
        hom_inv_id := hom_ext ((_root_.CommAlgCat.restrictScalarsIdIso.{u} k).hom_inv_id_app _)
          fun _ ↦ rfl
        inv_hom_id := hom_ext ((_root_.CommAlgCat.restrictScalarsIdIso.{u} k).inv_hom_id_app _)
          fun _ ↦ rfl })
    fun g ↦ hom_ext ((_root_.CommAlgCat.restrictScalarsIdIso.{u} k).hom.naturality g.alg)
      fun _ ↦ rfl

/-- Restricting scalars on Hodge pairs along `g.comp f` is naturally isomorphic to restricting
along `g` and then along `f`. -/
noncomputable def restrictScalarsCompIso {L : Type u} [CommRing L] (f : E →+* k) (g : k →+* L) :
    restrictScalars (g.comp f) ≅ restrictScalars g ⋙ restrictScalars f :=
  NatIso.ofComponents
    (fun X ↦
      { hom :=
          { alg := (_root_.CommAlgCat.restrictScalarsCompIso.{u} f g).hom.app X.baseAlg
            mod :=
              { toFun := id
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun r x ↦
                  congrArg (· • x)
                    (_root_.CommAlgCat.restrictScalarsCompIso_hom_app_hom_apply f g
                      X.baseAlg r).symm } }
        inv :=
          { alg := (_root_.CommAlgCat.restrictScalarsCompIso.{u} f g).inv.app X.baseAlg
            mod :=
              { toFun := id
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun r x ↦
                  congrArg (· • x)
                    (_root_.CommAlgCat.restrictScalarsCompIso_inv_app_hom_apply f g
                      X.baseAlg r).symm } }
        hom_inv_id := hom_ext ((_root_.CommAlgCat.restrictScalarsCompIso.{u} f g).hom_inv_id_app _)
          fun _ ↦ rfl
        inv_hom_id := hom_ext ((_root_.CommAlgCat.restrictScalarsCompIso.{u} f g).inv_hom_id_app _)
          fun _ ↦ rfl })
    fun h ↦ hom_ext ((_root_.CommAlgCat.restrictScalarsCompIso.{u} f g).hom.naturality h.alg)
      fun _ ↦ rfl

/-- The square-zero extension of a restricted Hodge pair is naturally isomorphic to the restriction
of scalars of the square-zero extension. -/
noncomputable def restrictScalarsSqZeroExtIso :
    restrictScalars f ⋙ sqZeroExt ≅ sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f :=
  NatIso.ofComponents
    (fun X ↦
      have hcomm (r : E) :
          algebraMap E (_root_.CommAlgCat.restrictScalarsObj f (sqZeroExt.obj X)) r =
            algebraMap E (sqZeroExt.obj ((restrictScalars f).obj X)) r :=
        have h1 := TrivSqZeroExt.algebraMap_eq_inl' (S := k) (R := X.baseAlg)
          (M := X.Index → X.baseAlg) (f r)
        have h2 := TrivSqZeroExt.algebraMap_eq_inl' (S := E)
          (R := _root_.CommAlgCat.restrictScalarsObj f X.baseAlg)
          (M := X.Index → _root_.CommAlgCat.restrictScalarsObj f X.baseAlg) r
        (_root_.CommAlgCat.algebraMap_restrictScalarsObj f (sqZeroExt.obj X) r).trans
          (h1.trans ((congrArg TrivSqZeroExt.inl
            (_root_.CommAlgCat.algebraMap_restrictScalarsObj f X.baseAlg r)).symm.trans h2.symm))
      { hom := _root_.CommAlgCat.ofHom
          (R := E) (X := (restrictScalars f ⋙ sqZeroExt).obj X)
          (Y := (sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f).obj X)
          { toRingHom := RingHom.id _
            commutes' := fun r ↦ (hcomm r).symm }
        inv := _root_.CommAlgCat.ofHom
          (R := E) (X := (sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f).obj X)
          (Y := (restrictScalars f ⋙ sqZeroExt).obj X)
          { toRingHom := RingHom.id _
            commutes' := fun r ↦ hcomm r }
        hom_inv_id := _root_.CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)
        inv_hom_id := _root_.CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl) })
    fun g ↦ _root_.CommAlgCat.hom_ext (AlgHom.ext fun ⟨a, m⟩ ↦ by
      have h1 := sqZeroExt_map_hom_apply ((restrictScalars f).map g) (a, m)
      have h2 := sqZeroExt_map_hom_apply g (a, m)
      have h3 := _root_.CommAlgCat.restrictScalarsMap_hom_apply f (sqZeroExt.map g) (a, m)
      have halg := _root_.CommAlgCat.restrictScalarsMap_hom_apply f g.alg a
      have hmod : ((restrictScalars f).map g).mod m = g.mod m :=
        congrArg (fun φ ↦ φ m) (restrictScalars_map_mod f g)
      refine h1.trans (Eq.trans ?_ (h3.trans h2).symm)
      exact congrArg₂ (· + ·) (congrArg TrivSqZeroExt.inl halg) (congrArg TrivSqZeroExt.inr hmod))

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

/-- Restriction of scalars intertwines the exterior-algebra functor `exteriorAlg` in `AlgCat`. -/
noncomputable def restrictScalarsExteriorAlgIso :
    restrictScalars f ⋙ exteriorAlg ≅ exteriorAlg ⋙ AlgCat.restrictScalars.{u} f :=
  NatIso.ofComponents
    (fun X ↦
      have hcomm (r : E) :
          algebraMap E ((exteriorAlg ⋙ AlgCat.restrictScalars.{u} f).obj X) r =
            algebraMap E ((restrictScalars f ⋙ exteriorAlg).obj X) r :=
        congrArg (algebraMap X.baseAlg (ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)))
          (_root_.CommAlgCat.algebraMap_restrictScalarsObj f X.baseAlg r).symm
      { hom := AlgCat.ofHom
          (R := E) (A := (restrictScalars f ⋙ exteriorAlg).obj X)
          (B := (exteriorAlg ⋙ AlgCat.restrictScalars.{u} f).obj X)
          { toRingHom := RingHom.id _
            commutes' := fun r ↦ (hcomm r).symm }
        inv := AlgCat.ofHom
          (R := E) (A := (exteriorAlg ⋙ AlgCat.restrictScalars.{u} f).obj X)
          (B := (restrictScalars f ⋙ exteriorAlg).obj X)
          { toRingHom := RingHom.id _
            commutes' := fun r ↦ hcomm r }
        hom_inv_id := AlgCat.hom_ext _ (AlgHom.ext fun _ ↦ rfl)
        inv_hom_id := AlgCat.hom_ext _ (AlgHom.ext fun _ ↦ rfl) })
    fun g ↦ AlgCat.hom_ext _ (AlgHom.ext fun x ↦ by
      have h1 := exteriorAlg_map_hom_apply ((restrictScalars f).map g) x
      have h2 := exteriorAlg_map_hom_apply g x
      rw [AlgCat.hom_comp, AlgCat.hom_comp, AlgHom.comp_apply, AlgHom.comp_apply,
        Functor.comp_map, Functor.comp_map]
      exact h1.trans <| by
        rw [restrictScalars_map_mod]
        exact h2.symm)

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

/-- Restriction of scalars preserves the exterior-algebra coefficient functor in `AddCommGrpCat`,
obtained by forgetting `restrictScalarsExteriorAlgIso f`. -/
noncomputable def restrictScalarsExteriorIso :
    restrictScalars f ⋙ exteriorAddCommGrp ≅ exteriorAddCommGrp :=
  Functor.isoWhiskerRight (restrictScalarsExteriorAlgIso f)
    (forget₂ (AlgCat.{u} E) (ModuleCat.{u} E) ⋙ forget₂ (ModuleCat.{u} E) AddCommGrpCat.{u})

/-- The forward component of `restrictScalarsExteriorIso f` acts as the identity on elements. -/
@[simp]
theorem restrictScalarsExteriorIso_hom_app_apply (X : HodgePair.{u} k)
    (x : (restrictScalars f ⋙ exteriorAddCommGrp).obj X) :
    ((restrictScalarsExteriorIso f).hom.app X) x = x :=
  (rfl)

/-- The inverse component of `restrictScalarsExteriorIso f` acts as the identity on elements. -/
@[simp]
theorem restrictScalarsExteriorIso_inv_app_apply (X : HodgePair.{u} k)
    (x : exteriorAddCommGrp.obj X) :
    ((restrictScalarsExteriorIso f).inv.app X) x = x :=
  (rfl)

/-- Whiskering `exteriorAction c` on the left by `restrictScalars f` intertwines with
`exteriorAction (f c)` via `restrictScalarsExteriorIso f`. -/
theorem whiskerLeft_restrictScalars_exteriorAction (c : E) :
    (restrictScalars f).whiskerLeft (exteriorAction (k := E) c).asHom ≫
        (restrictScalarsExteriorIso f).hom =
      (restrictScalarsExteriorIso f).hom ≫ (exteriorAction (k := k) (f c)).asHom := by
  refine NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerLeft_app,
    restrictScalarsExteriorIso_hom_app_apply]
  have h1 := Functor.moduleScalarAction_app_apply
    (exteriorAlg ⋙ forget₂ (AlgCat.{u} E) (ModuleCat.{u} E)) c ((restrictScalars f).obj X) x
  have h2 := Functor.moduleScalarAction_app_apply
    (exteriorAlg ⋙ forget₂ (AlgCat.{u} k) (ModuleCat.{u} k)) (f c) X x
  let yE : ExteriorAlgebra (_root_.CommAlgCat.restrictScalarsObj f X.baseAlg)
      (X.Index → _root_.CommAlgCat.restrictScalarsObj f X.baseAlg) := x
  let yk : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg) := x
  have hsmul : c • yE = f c • yk := by
    rw [← algebraMap_smul (_root_.CommAlgCat.restrictScalarsObj f X.baseAlg) c yE,
      ← algebraMap_smul X.baseAlg (f c) yk]
    exact congrArg (· • yk) (_root_.CommAlgCat.algebraMap_restrictScalarsObj f X.baseAlg c)
  exact h1.trans (hsmul.trans h2.symm)

/-- Whiskering `scaleEnd (f c)` on the right by `restrictScalars f` agrees with whiskering
`scaleEnd c` on the left by `restrictScalars f`. -/
theorem whiskerRight_scaleEnd_restrictScalars (c : E) :
    Functor.whiskerRight (scaleEnd (f c)) (restrictScalars f) =
      (restrictScalars f).whiskerLeft (scaleEnd c) := by
  refine NatTrans.ext (funext fun X ↦ hom_ext ?_ fun i ↦ ?_)
  · simp only [Functor.whiskerRight_app, Functor.whiskerLeft_app, restrictScalars_map_alg,
      scaleEnd_app_alg]
    exact (_root_.CommAlgCat.restrictScalars f).map_id X.baseAlg
  · have h1 := scaleEnd_app_mod_apply (f c) X (Pi.single i 1)
    have h2 := scaleEnd_app_mod_apply c ((restrictScalars f).obj X) (Pi.single i 1)
    simp only [Functor.whiskerRight_app, Functor.whiskerLeft_app, restrictScalars_map_mod]
    exact h1.trans ((congrArg (· • Pi.single i (1 : X.baseAlg))
      (_root_.CommAlgCat.algebraMap_restrictScalarsObj f X.baseAlg c).symm).trans h2.symm)


/-- The algebra component of `(restrictScalarsIdIso k).hom.app X` is
`(CommAlgCat.restrictScalarsIdIso k).hom.app X.baseAlg`. -/
@[simp]
theorem restrictScalarsIdIso_hom_app_alg (k : Type u) [CommRing k] (X : HodgePair.{u} k) :
    ((restrictScalarsIdIso k).hom.app X).alg =
      (_root_.CommAlgCat.restrictScalarsIdIso.{u} k).hom.app X.baseAlg :=
  (rfl)

/-- The module component of `(restrictScalarsIdIso k).hom.app X` acts as the identity. -/
@[simp]
theorem restrictScalarsIdIso_hom_app_mod_apply (k : Type u) [CommRing k] (X : HodgePair.{u} k)
    (v : X.Index → X.baseAlg) :
    ((restrictScalarsIdIso k).hom.app X).mod v = v :=
  (rfl)

/-- The algebra component of `(restrictScalarsCompIso f g).inv.app X` is
`(CommAlgCat.restrictScalarsCompIso f g).inv.app X.baseAlg`. -/
@[simp]
theorem restrictScalarsCompIso_inv_app_alg {L : Type u} [CommRing L] (f : E →+* k) (g : k →+* L)
    (X : HodgePair.{u} L) :
    ((restrictScalarsCompIso f g).inv.app X).alg =
      (_root_.CommAlgCat.restrictScalarsCompIso.{u} f g).inv.app X.baseAlg :=
  (rfl)

/-- The module component of `(restrictScalarsCompIso f g).inv.app X` acts as the identity. -/
@[simp]
theorem restrictScalarsCompIso_inv_app_mod_apply {L : Type u} [CommRing L] (f : E →+* k)
    (g : k →+* L) (X : HodgePair.{u} L) (v : X.Index → X.baseAlg) :
    ((restrictScalarsCompIso f g).inv.app X).mod v = v :=
  (rfl)


/-- The algebra map of `(restrictScalarsIdIso k).hom.app X` acts as the identity on elements. -/
@[simp]
theorem restrictScalarsIdIso_hom_app_alg_hom_apply (k : Type u) [CommRing k] (X : HodgePair.{u} k)
    (a : X.baseAlg) :
    (((restrictScalarsIdIso k).hom.app X).alg).hom a = a :=
  _root_.CommAlgCat.restrictScalarsIdIso_hom_app_hom_apply k X.baseAlg a

/-- The algebra map of `(restrictScalarsCompIso f g).inv.app X` acts as the identity on elements. -/
@[simp]
theorem restrictScalarsCompIso_inv_app_alg_hom_apply {L : Type u} [CommRing L] (f : E →+* k)
    (g : k →+* L) (X : HodgePair.{u} L) (a : X.baseAlg) :
    (((restrictScalarsCompIso f g).inv.app X).alg).hom a = a :=
  _root_.CommAlgCat.restrictScalarsCompIso_inv_app_hom_apply f g X.baseAlg a


/-- Coherence of `restrictScalarsExteriorIso` with `restrictScalarsIdIso`. -/
theorem whiskerRight_restrictScalarsIdIso_exteriorAddCommGrp (k : Type u) [CommRing k] :
    Functor.whiskerRight (restrictScalarsIdIso k).hom (exteriorAddCommGrp (k := k)) ≫ 𝟙 _ =
      (restrictScalarsExteriorIso (RingHom.id k)).hom := by
  refine NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun y ↦ ?_))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerRight_app,
    NatTrans.id_app, ConcreteCategory.id_apply]
  have hmap := exteriorAddCommGrp_map_apply ((restrictScalarsIdIso k).hom.app X) y
  have hiso := restrictScalarsExteriorIso_hom_app_apply (RingHom.id k) X y
  refine hmap.trans (Eq.trans ?_ hiso.symm)
  refine ExteriorAlgebra.induction (fun r ↦ ?_) (fun v ↦ ?_) (fun a b ha hb ↦ ?_)
    (fun a b ha hb ↦ ?_) (y : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg))
  · exact (ExteriorAlgebra.semilinearMap_algebraMap _ r).trans
      (congrArg _ (restrictScalarsIdIso_hom_app_alg_hom_apply k X r))
  · exact (ExteriorAlgebra.semilinearMap_ι _ v).trans
      (congrArg _ (restrictScalarsIdIso_hom_app_mod_apply k X v))
  · exact (map_mul (ExteriorAlgebra.semilinearMap _) a b).trans (congrArg₂ (· * ·) ha hb)
  · exact (_root_.map_add _ a b).trans (congrArg₂ (· + ·) ha hb)

/-- Coherence of `restrictScalarsSqZeroExtIso` with `restrictScalarsIdIso`. -/
theorem restrictScalarsSqZeroExtIso_inv_comp_id (k : Type u) [CommRing k] :
    (restrictScalarsSqZeroExtIso (RingHom.id k)).inv ≫
        Functor.whiskerRight (restrictScalarsIdIso k).hom sqZeroExt =
      sqZeroExt.whiskerLeft (_root_.CommAlgCat.restrictScalarsIdIso.{u} k).hom := by
  refine NatTrans.ext (funext fun X ↦ _root_.CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_))
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    _root_.CommAlgCat.hom_comp, AlgHom.comp_apply, restrictScalarsSqZeroExtIso_inv_app_hom_apply]
  have hmap := sqZeroExt_map_hom_apply ((restrictScalarsIdIso k).hom.app X) z
  have hiso := _root_.CommAlgCat.restrictScalarsIdIso_hom_app_hom_apply k (sqZeroExt.obj X) z
  refine hmap.trans (Eq.trans ?_ hiso.symm)
  exact (congrArg₂ (· + ·)
    (congrArg TrivSqZeroExt.inl (restrictScalarsIdIso_hom_app_alg_hom_apply k X z.fst))
    (congrArg TrivSqZeroExt.inr (restrictScalarsIdIso_hom_app_mod_apply k X z.snd))).trans
    (TrivSqZeroExt.inl_fst_add_inr_snd_eq z)

/-- Coherence of `restrictScalarsExteriorIso` with `restrictScalarsCompIso`. -/
theorem whiskerRight_restrictScalarsCompIso_exteriorAddCommGrp {L : Type u} [CommRing L]
    (f : E →+* k) (g : k →+* L) :
    Functor.whiskerRight (restrictScalarsCompIso f g).inv (exteriorAddCommGrp (k := E)) ≫
        (restrictScalarsExteriorIso (g.comp f)).hom =
      (restrictScalars g).whiskerLeft (restrictScalarsExteriorIso f).hom ≫
        (restrictScalarsExteriorIso g).hom := by
  refine NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun y ↦ ?_))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, restrictScalarsExteriorIso_hom_app_apply]
  have hmap := exteriorAddCommGrp_map_apply ((restrictScalarsCompIso f g).inv.app X) y
  have hiso := restrictScalarsExteriorIso_hom_app_apply f ((restrictScalars g).obj X) y
  refine hmap.trans (Eq.trans ?_ hiso.symm)
  refine ExteriorAlgebra.induction (fun r ↦ ?_) (fun v ↦ ?_) (fun a b ha hb ↦ ?_)
    (fun a b ha hb ↦ ?_) (y : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg))
  · exact (ExteriorAlgebra.semilinearMap_algebraMap _ r).trans
      (congrArg _ (restrictScalarsCompIso_inv_app_alg_hom_apply f g X r))
  · exact (ExteriorAlgebra.semilinearMap_ι _ v).trans
      (congrArg _ (restrictScalarsCompIso_inv_app_mod_apply f g X v))
  · exact (map_mul (ExteriorAlgebra.semilinearMap _) a b).trans (congrArg₂ (· * ·) ha hb)
  · exact (_root_.map_add _ a b).trans (congrArg₂ (· + ·) ha hb)

/-- Coherence of `restrictScalarsSqZeroExtIso` with `restrictScalarsCompIso`. -/
theorem restrictScalarsSqZeroExtIso_inv_comp_comp {L : Type u} [CommRing L]
    (f : E →+* k) (g : k →+* L) :
    (Functor.whiskerRight (restrictScalarsSqZeroExtIso g).inv
        (_root_.CommAlgCat.restrictScalars f) ≫
        (restrictScalars g).whiskerLeft (restrictScalarsSqZeroExtIso f).inv) ≫
        Functor.whiskerRight (restrictScalarsCompIso f g).inv sqZeroExt =
      sqZeroExt.whiskerLeft (_root_.CommAlgCat.restrictScalarsCompIso.{u} f g).inv ≫
        (restrictScalarsSqZeroExtIso (g.comp f)).inv := by
  refine NatTrans.ext (funext fun X ↦ _root_.CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_))
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    _root_.CommAlgCat.hom_comp, AlgHom.comp_apply, restrictScalarsSqZeroExtIso_inv_app_hom_apply]
  have hmap := sqZeroExt_map_hom_apply ((restrictScalarsCompIso f g).inv.app X) z
  have hiso := _root_.CommAlgCat.restrictScalarsCompIso_inv_app_hom_apply f g (sqZeroExt.obj X) z
  refine hmap.trans (Eq.trans ?_ hiso.symm)
  exact (congrArg₂ (· + ·)
    (congrArg TrivSqZeroExt.inl (restrictScalarsCompIso_inv_app_alg_hom_apply f g X z.fst))
    (congrArg TrivSqZeroExt.inr (restrictScalarsCompIso_inv_app_mod_apply f g X z.snd))).trans
    (TrivSqZeroExt.inl_fst_add_inr_snd_eq z)

end TauCeti.CommAlgCat.HodgePair
