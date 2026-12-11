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
`TauCeti.CommAlgCat.HodgePair.restrictScalars f : HodgePair k ⥤ HodgePair E` that intertwines
square-zero extensions (`restrictScalarsSqZeroExtIso f`), preserves the exterior-algebra
coefficient functor (`restrictScalarsExteriorIso f`), and carries scalar multiplication by `c : E`
to scalar multiplication by `f c : k`.

## Main definitions and results

* `TauCeti.CommAlgCat.HodgePair.restrictScalars`: restriction-of-scalars functor
  `HodgePair k ⥤ HodgePair E` along `f : E →+* k`, with `@[simp]` characterizing lemmas
  `restrictScalars_obj_baseAlg`, `restrictScalars_obj_Index`, `restrictScalars_map_alg`, and
  `restrictScalars_map_mod`.
* `TauCeti.CommAlgCat.HodgePair.restrictScalarsSqZeroExtIso`: natural isomorphism
  `restrictScalars f ⋙ sqZeroExt ≅ sqZeroExt ⋙ CommAlgCat.restrictScalars f`, with component
  lemmas `restrictScalarsSqZeroExtIso_hom_app_hom_apply` and
  `restrictScalarsSqZeroExtIso_inv_app_hom_apply`.
* `TauCeti.CommAlgCat.HodgePair.restrictScalarsExteriorIso`: natural isomorphism
  `restrictScalars f ⋙ exteriorAddCommGrp ≅ exteriorAddCommGrp`, with component lemmas
  `restrictScalarsExteriorIso_hom_app_apply` and `restrictScalarsExteriorIso_inv_app_apply`.
* `TauCeti.CommAlgCat.HodgePair.whiskerLeft_restrictScalars_exteriorAction`: compatibility of
  restriction of scalars with `exteriorAction`.
* `TauCeti.CommAlgCat.HodgePair.whiskerRight_scaleEnd_restrictScalars`: compatibility of
  restriction of scalars with `scaleEnd`.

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
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The underlying algebra of `(restrictScalars f).obj X` is `restrictScalarsObj f X.baseAlg`. -/
@[simp]
theorem restrictScalars_obj_baseAlg (X : HodgePair.{u} k) :
    ((restrictScalars f).obj X).baseAlg = _root_.CommAlgCat.restrictScalarsObj f X.baseAlg :=
  rfl

/-- The index type of `(restrictScalars f).obj X` is `X.Index`. -/
@[simp]
theorem restrictScalars_obj_Index (X : HodgePair.{u} k) :
    ((restrictScalars f).obj X).Index = X.Index :=
  rfl

/-- The algebra component of `(restrictScalars f).map g` is `restrictScalarsMap f g.alg`. -/
@[simp]
theorem restrictScalars_map_alg {X Y : HodgePair.{u} k} (g : X ⟶ Y) :
    ((restrictScalars f).map g).alg = _root_.CommAlgCat.restrictScalarsMap f g.alg :=
  rfl

/-- The module-index component of `(restrictScalars f).map g` is `g.mod`. -/
@[simp]
theorem restrictScalars_map_mod {X Y : HodgePair.{u} k} (g : X ⟶ Y) :
    ((restrictScalars f).map g).mod = g.mod :=
  rfl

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

/-- The forward component of `restrictScalarsSqZeroExtIso f` acts as the identity on elements. -/
@[simp]
theorem restrictScalarsSqZeroExtIso_hom_app_hom_apply (X : HodgePair.{u} k)
    (z : (restrictScalars f ⋙ sqZeroExt).obj X) :
    ((restrictScalarsSqZeroExtIso f).hom.app X).hom z = z := by
  rfl

/-- The inverse component of `restrictScalarsSqZeroExtIso f` acts as the identity on elements. -/
@[simp]
theorem restrictScalarsSqZeroExtIso_inv_app_hom_apply (X : HodgePair.{u} k)
    (z : (sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f).obj X) :
    ((restrictScalarsSqZeroExtIso f).inv.app X).hom z = z := by
  rfl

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

/-- The forward component of `restrictScalarsExteriorIso f` acts as the identity on elements. -/
@[simp]
theorem restrictScalarsExteriorIso_hom_app_apply (X : HodgePair.{u} k)
    (x : (restrictScalars f ⋙ exteriorAddCommGrp).obj X) :
    ((restrictScalarsExteriorIso f).hom.app X) x = x := by
  rfl

/-- The inverse component of `restrictScalarsExteriorIso f` acts as the identity on elements. -/
@[simp]
theorem restrictScalarsExteriorIso_inv_app_apply (X : HodgePair.{u} k)
    (x : exteriorAddCommGrp.obj X) :
    ((restrictScalarsExteriorIso f).inv.app X) x = x := by
  rfl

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
    rw [restrictScalars_map_alg, scaleEnd_app_alg, scaleEnd_app_alg]
    exact (_root_.CommAlgCat.restrictScalars f).map_id X.baseAlg
  · simp only [Functor.whiskerRight_app, Functor.whiskerLeft_app]
    exact (scaleEnd_app_mod_apply (f c) X (Pi.single i 1)).trans
      (scaleEnd_app_mod_apply c ((restrictScalars f).obj X) (Pi.single i 1)).symm

end TauCeti.CommAlgCat.HodgePair
