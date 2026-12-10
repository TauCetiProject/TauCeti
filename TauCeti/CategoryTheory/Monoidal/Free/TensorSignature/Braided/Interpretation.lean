/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Functor
public import TauCeti.CategoryTheory.Monoidal.Free.TensorSignature.Braided.Basic
public import TauCeti.CategoryTheory.Monoidal.Free.TensorSignature.Interpretation

/-!
# The universal property of the free braided monoidal category

An interpretation of a tensor signature `S` in a braided monoidal category `D` is an
interpretation in its underlying monoidal category (`TauCeti.TensorSignature.Interpretation S D`):
an object for every generating object and, for every coupon, a morphism between the
interpretations of its source and target words. The braiding imposes no condition on the
generators, and morphisms of interpretations are, as before, isomorphisms of the generating objects
commuting with the coupons.

Restricting a strong braided functor out of the free braided monoidal category `S.FreeBraided` to
the generators gives an interpretation, and `TauCeti.TensorSignature.FreeBraided.lift` extends an
interpretation to such a functor. The main result is that restriction and extension are inverse
equivalences between the groupoid of interpretations of `S` in `D` and the groupoid
`Core (TauCeti.BraidedFunctor S.FreeBraided D)` of strong braided functors `S.FreeBraided ⥤ D` and
monoidal natural isomorphisms. Neither the target nor the functors are assumed strict, and no
symmetry is assumed.

## Main definitions and results

* `TensorSignature.Interpretation.braidedExtension` and
  `TensorSignature.Interpretation.braidedRestriction`: extension of interpretations to strong
  braided functors out of `S.FreeBraided`, and restriction of such functors to the generators.
* `TensorSignature.Interpretation.equivCoreBraidedFunctor`: the equivalence of groupoids between
  interpretations of `S` in `D` and strong braided functors `S.FreeBraided ⥤ D`.

This is the universal property of the free braided monoidal category on a tensor scheme in its
groupoid form (Joyal–Street, *The geometry of tensor calculus I*, §3). The construction follows
the corresponding statement for the free monoidal category,
`TauCeti.TensorSignature.Interpretation.equivCoreMonoidalFunctor`.

## References

* A. Joyal and R. Street, *The geometry of tensor calculus I*, Adv. Math. 88 (1991), §3.
* P. Selinger, *A survey of graphical languages for monoidal categories*, New Structures for
  Physics, Lecture Notes in Phys. 813 (2011), §3.3.
-/

public section

universe u v u' v'

open CategoryTheory MonoidalCategory FreeMonoidalCategory

namespace TauCeti.TensorSignature.Interpretation

open FreeBraided

variable (S : TensorSignature.{u, v}) (D : Type u') [Category.{v'} D] [MonoidalCategory D]
  [BraidedCategory D]

variable {S D} in
/-- A morphism of interpretations commutes with the coupons through the `FreeBraided.wordIso` of
the lifts to the free braided monoidal category. This is the hypothesis of
`FreeBraided.monoidalNatIso` for the lifts. -/
theorem freeBraidedLift_map_coupon_comp_wordIso_hom {I J : Interpretation S D} (φ : I ⟶ J)
    (g : S.Coupon) : (lift I.obj I.coupon).map (FreeBraided.coupon g) ≫
      (wordIso (lift I.obj I.coupon) (lift J.obj J.coupon) φ.iso ⟨S.tgt g⟩).hom =
      (wordIso (lift I.obj I.coupon) (lift J.obj J.coupon) φ.iso ⟨S.src g⟩).hom ≫
        (lift J.obj J.coupon).map (FreeBraided.coupon g) := by
  rw [wordIso_lift_lift, wordIso_lift_lift, lift_map_coupon, lift_map_coupon]
  exact φ.comm g

/-- Extension of interpretations of `S` to strong braided functors out of the free braided
monoidal category, by `FreeBraided.lift`, and of their morphisms to monoidal natural isomorphisms,
by `FreeBraided.monoidalNatIso`. -/
@[expose, simps obj_of]
def braidedExtension : Interpretation S D ⥤ Core (BraidedFunctor S.FreeBraided D) where
  obj I := ⟨.of (lift I.obj I.coupon)⟩
  -- Instance search cannot unify the type of `φ.iso` with the objects of the lifts, so the
  -- monoidality of `monoidalNatIso` is supplied explicitly.
  map φ := ⟨@BraidedFunctor.isoMk _ _ _ _ _ _ _ _ (.of _) (.of _)
    (monoidalNatIso (freeBraidedLift_map_coupon_comp_wordIso_hom φ))
    (isMonoidal_monoidalNatIso_hom (freeBraidedLift_map_coupon_comp_wordIso_hom φ))⟩
  -- By definition of `Core` and `BraidedFunctor.isoMk`, the components at the generating objects
  -- are those of `monoidalNatIso`, given by `monoidalNatIso_hom_app_of`.
  map_id _ := Core.hom_ext <| BraidedFunctor.hom_ext <| natTrans_ext fun a ↦
    monoidalNatIso_hom_app_of _ a
  map_comp φ ψ := Core.hom_ext <| BraidedFunctor.hom_ext <| natTrans_ext fun a ↦
    (monoidalNatIso_hom_app_of _ a).trans <| congrArg₂ (· ≫ ·)
      (monoidalNatIso_hom_app_of (freeBraidedLift_map_coupon_comp_wordIso_hom φ) a).symm
      (monoidalNatIso_hom_app_of (freeBraidedLift_map_coupon_comp_wordIso_hom ψ) a).symm

variable {S D} in
/-- The components of the braided extension of a morphism of interpretations are the extensions
of its isomorphisms to tensor words. -/
theorem braidedExtension_map_iso_hom_hom_app {I J : Interpretation S D} (φ : I ⟶ J)
    (X : S.FreeBraided) :
    ((braidedExtension S D).map φ).iso.hom.hom.app X = (projectObjIso φ.iso X.as).hom :=
  (monoidalNatIso_hom_app _ X).trans (congrArg Iso.hom (wordIso_lift_lift _ _ φ.iso X.as))

variable {S D} in
/-- The inverses of the components of the braided extension of a morphism of interpretations are
the inverses of the extensions of its isomorphisms to tensor words. -/
theorem braidedExtension_map_iso_inv_hom_app {I J : Interpretation S D} (φ : I ⟶ J)
    (X : S.FreeBraided) :
    ((braidedExtension S D).map φ).iso.inv.hom.app X = (projectObjIso φ.iso X.as).inv := by
  rw [← BraidedFunctor.toFunctorIso_inv, ← Iso.app_inv]
  exact congrArg Iso.inv (Iso.ext (braidedExtension_map_iso_hom_hom_app φ X))

variable {S D} in
/-- The components of the braided extension of a morphism of interpretations at the generating
objects are its isomorphisms. -/
@[simp]
theorem braidedExtension_map_iso_hom_hom_app_of {I J : Interpretation S D} (φ : I ⟶ J)
    (a : S.Obj) : ((braidedExtension S D).map φ).iso.hom.hom.app (of a) = (φ.iso a).hom :=
  -- `(of a).as` is the word `.of a` by definition.
  (braidedExtension_map_iso_hom_hom_app φ (of a)).trans
    (congrArg Iso.hom (projectObjIso_of φ.iso a))

variable {S D} in
/-- The inverses of the components of the braided extension of a morphism of interpretations at
the generating objects are the inverses of its isomorphisms. -/
@[simp]
theorem braidedExtension_map_iso_inv_hom_app_of {I J : Interpretation S D} (φ : I ⟶ J)
    (a : S.Obj) : ((braidedExtension S D).map φ).iso.inv.hom.app (of a) = (φ.iso a).inv :=
  -- `(of a).as` is the word `.of a` by definition.
  (braidedExtension_map_iso_inv_hom_app φ (of a)).trans
    (congrArg Iso.inv (projectObjIso_of φ.iso a))

/-- Restriction of strong braided functors out of the free braided monoidal category to
interpretations of `S`: the images of the generating objects, and the images of the coupons
conjugated by the comparisons `FreeBraided.mapWordIso`. Monoidal natural isomorphisms restrict to
their components at the generating objects. -/
@[expose, simps obj_obj obj_coupon map_iso]
def braidedRestriction : Core (BraidedFunctor S.FreeBraided D) ⥤ Interpretation S D where
  obj F :=
    { obj a := F.of.obj (of a)
      coupon g := (mapWordIso F.of.toFunctor (S.src g)).inv ≫ F.of.map (FreeBraided.coupon g) ≫
        (mapWordIso F.of.toFunctor (S.tgt g)).hom }
  map {F G} α :=
    { iso a := (BraidedFunctor.toFunctorIso α.iso).app (of a)
      comm g := by
        rw [projectObjIso_app, projectObjIso_app]
        simp }
  map_id F := hom_ext fun a ↦ by simp
  map_comp α β := hom_ext fun a ↦ by simp

variable {S D} in
/-- Restricting the braided extension of an interpretation gives back its coupons. -/
theorem braidedRestriction_obj_braidedExtension_obj_coupon (I : Interpretation S D)
    (g : S.Coupon) :
    ((braidedRestriction S D).obj ((braidedExtension S D).obj I)).coupon g = I.coupon g := by
  -- The restricted coupon is stated for the objects of the restriction; `change` exposes it as
  -- the conjugate of the coupon of `lift I.obj I.coupon`, whose objects are those of `I` only
  -- after unfolding `lift`, so neither `rw` nor `dsimp` can reach this form.
  change (mapWordIso (lift I.obj I.coupon) (S.src g)).inv ≫
    (lift I.obj I.coupon).map (FreeBraided.coupon g) ≫
      (mapWordIso (lift I.obj I.coupon) (S.tgt g)).hom = I.coupon g
  rw [mapWordIso_lift, mapWordIso_lift, lift_map_coupon, Iso.refl_inv, Iso.refl_hom]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The unit of the equivalence: restricting the braided extension of an interpretation gives
back the interpretation. -/
def braidedUnitIso : 𝟭 (Interpretation S D) ≅ braidedExtension S D ⋙ braidedRestriction S D :=
  NatIso.ofComponents
    (fun I ↦ (Groupoid.isoEquivHom _ _).symm ⟨fun a ↦ Iso.refl (I.obj a), fun g ↦ by
      have h (X : FreeMonoidalCategory S.Obj) :
          (projectObjIso
            (g := ((braidedRestriction S D).obj ((braidedExtension S D).obj I)).obj)
            (fun a ↦ Iso.refl (I.obj a)) X).hom = 𝟙 (projectObj I.obj X) :=
        congrArg Iso.hom (projectObjIso_refl X)
      rw [h, h]
      -- The identities are typed at the objects of `I`, which are those of the restriction of its
      -- extension only after unfolding `lift`.
      exact (Category.comp_id _).trans
        ((braidedRestriction_obj_braidedExtension_obj_coupon I g).symm.trans
          (Category.id_comp _).symm)⟩)
    -- The components of `braidedRestriction.map` and of identities and composites of
    -- interpretations are by definition the components at `of a` and the identities and
    -- composites of isomorphisms; the identities are typed at the objects of `I`, which are those
    -- of the restriction of its extension only after unfolding `lift`, so `simp` cannot cancel
    -- them.
    fun φ ↦ hom_ext fun a ↦
      (Category.comp_id _).trans
        ((braidedExtension_map_iso_hom_hom_app_of φ a).symm.trans (Category.id_comp _).symm)

variable {S D} in
@[simp]
theorem braidedUnitIso_hom_app_iso (I : Interpretation S D) (a : S.Obj) :
    ((braidedUnitIso S D).hom.app I).iso a = Iso.refl (I.obj a) :=
  (rfl)

variable {S D} in
@[simp]
theorem braidedUnitIso_inv_app_iso (I : Interpretation S D) (a : S.Obj) :
    ((braidedUnitIso S D).inv.app I).iso a = Iso.refl (I.obj a) :=
  (rfl)

/-- The coupons of the lift of the restriction of a strong braided functor `F` commute with those
of `F` through the identities of the generating objects: the hypothesis of
`FreeBraided.monoidalNatIso` for the counit of the equivalence. -/
private theorem freeBraidedLift_map_coupon_comp_wordIso_refl_hom {S : TensorSignature.{u, v}}
    {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
    (F : S.FreeBraided ⥤ D) [F.Monoidal] (g : S.Coupon) :
    (lift (fun a ↦ F.obj (of a)) fun g ↦ (mapWordIso F (S.src g)).inv ≫
        F.map (FreeBraided.coupon g) ≫ (mapWordIso F (S.tgt g)).hom).map
        (FreeBraided.coupon g) ≫
      (wordIso (lift (fun a ↦ F.obj (of a)) fun g ↦ (mapWordIso F (S.src g)).inv ≫
        F.map (FreeBraided.coupon g) ≫ (mapWordIso F (S.tgt g)).hom) F
        (fun a ↦ Iso.refl (F.obj (of a))) ⟨S.tgt g⟩).hom =
      (wordIso (lift (fun a ↦ F.obj (of a)) fun g ↦ (mapWordIso F (S.src g)).inv ≫
        F.map (FreeBraided.coupon g) ≫ (mapWordIso F (S.tgt g)).hom) F
        (fun a ↦ Iso.refl (F.obj (of a))) ⟨S.src g⟩).hom ≫ F.map (FreeBraided.coupon g) := by
  rw [← Iso.eq_comp_inv, Category.assoc, wordIso_lift_refl, wordIso_lift_refl]
  exact lift_map_coupon _ _ g

variable {S D} in
/-- The component of the counit of the equivalence at a strong braided functor `F`: the monoidal
natural isomorphism from the extension of the restriction of `F` to `F` which is the identity at
the generating objects. -/
private def braidedCounitApp (F : Core (BraidedFunctor S.FreeBraided D)) :
    (braidedExtension S D).obj ((braidedRestriction S D).obj F) ≅ F :=
  -- As for `braidedExtension`, the monoidality of `monoidalNatIso` is supplied explicitly.
  Core.isoMk <| @BraidedFunctor.isoMk _ _ _ _ _ _ _ _ (.of _) F.of
    (monoidalNatIso (freeBraidedLift_map_coupon_comp_wordIso_refl_hom F.of.toFunctor))
    (isMonoidal_monoidalNatIso_hom
      (freeBraidedLift_map_coupon_comp_wordIso_refl_hom F.of.toFunctor))

/-- The counit of the equivalence: the braided extension of the restriction of a strong braided
functor is isomorphic to it, by the identities at the generating objects. -/
def braidedCounitIso :
    braidedRestriction S D ⋙ braidedExtension S D ≅ 𝟭 (Core (BraidedFunctor S.FreeBraided D)) :=
  NatIso.ofComponents braidedCounitApp fun α ↦ Core.hom_ext <| BraidedFunctor.hom_ext <|
    natTrans_ext fun a ↦ by
      have h (F : Core (BraidedFunctor S.FreeBraided D)) :
          (braidedCounitApp F).hom.iso.hom.hom.app (of a) = 𝟙 (F.of.obj (of a)) :=
        monoidalNatIso_hom_app_of _ a
      simp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, coreCategory_comp_iso,
        Iso.trans_hom, BraidedFunctor.comp_hom, NatTrans.comp_app,
        braidedExtension_map_iso_hom_hom_app_of, braidedRestriction_map_iso, Iso.app_hom,
        BraidedFunctor.toFunctorIso_hom, h, Functor.id_map]
      -- The identities are typed at the objects of the source and target of `α`, which are those
      -- of the extensions of their restrictions only after unfolding `lift`.
      exact (Category.comp_id _).trans (Category.id_comp _).symm

variable {S D} in
/-- The counit of the equivalence at a tensor word is the inverse of the comparison
`FreeBraided.mapWordIso`. -/
theorem braidedCounitIso_hom_app_iso_hom_hom_app (F : Core (BraidedFunctor S.FreeBraided D))
    (X : S.FreeBraided) :
    ((braidedCounitIso S D).hom.app F).iso.hom.hom.app X =
      (mapWordIso F.of.toFunctor X.as).inv :=
  (monoidalNatIso_hom_app _ X).trans (congrArg Iso.hom (wordIso_lift_refl _ _ X.as))

variable {S D} in
/-- The inverse of the counit of the equivalence at a tensor word is the comparison
`FreeBraided.mapWordIso`. -/
theorem braidedCounitIso_hom_app_iso_inv_hom_app (F : Core (BraidedFunctor S.FreeBraided D))
    (X : S.FreeBraided) :
    ((braidedCounitIso S D).hom.app F).iso.inv.hom.app X =
      (mapWordIso F.of.toFunctor X.as).hom := by
  rw [← BraidedFunctor.toFunctorIso_inv, ← Iso.app_inv, ← Iso.symm_inv (mapWordIso _ _)]
  exact congrArg Iso.inv (Iso.ext (braidedCounitIso_hom_app_iso_hom_hom_app F X))

variable {S D} in
/-- The counit of the equivalence is the identity at the generating objects. -/
@[simp]
theorem braidedCounitIso_hom_app_iso_hom_hom_app_of (F : Core (BraidedFunctor S.FreeBraided D))
    (a : S.Obj) :
    ((braidedCounitIso S D).hom.app F).iso.hom.hom.app (of a) = 𝟙 (F.of.obj (of a)) :=
  -- `(of a).as` is the word `.of a` by definition.
  (braidedCounitIso_hom_app_iso_hom_hom_app F (of a)).trans
    ((congrArg Iso.inv (mapWordIso_of F.of.toFunctor a)).trans (Iso.refl_inv _))

variable {S D} in
/-- The inverse of the counit of the equivalence is the identity at the generating objects. -/
@[simp]
theorem braidedCounitIso_hom_app_iso_inv_hom_app_of (F : Core (BraidedFunctor S.FreeBraided D))
    (a : S.Obj) :
    ((braidedCounitIso S D).hom.app F).iso.inv.hom.app (of a) = 𝟙 (F.of.obj (of a)) :=
  -- `(of a).as` is the word `.of a` by definition.
  (braidedCounitIso_hom_app_iso_inv_hom_app F (of a)).trans
    ((congrArg Iso.hom (mapWordIso_of F.of.toFunctor a)).trans (Iso.refl_hom _))

variable {S D} in
/-- The inverse of the counit of the equivalence is given by the inverse isomorphisms. -/
@[simp]
theorem braidedCounitIso_inv_app_iso (F : Core (BraidedFunctor S.FreeBraided D)) :
    ((braidedCounitIso S D).inv.app F).iso = ((braidedCounitIso S D).hom.app F).iso.symm :=
  (rfl)

/-- **The universal property of the free braided monoidal category on a tensor signature**, in its
groupoid form: extension and restriction are inverse equivalences between the interpretations of
`S` in a braided monoidal category `D` and the strong braided functors `S.FreeBraided ⥤ D` with
monoidal natural isomorphisms. -/
@[expose, simps functor inverse unitIso counitIso]
def equivCoreBraidedFunctor :
    Interpretation S D ≌ Core (BraidedFunctor S.FreeBraided D) where
  functor := braidedExtension S D
  inverse := braidedRestriction S D
  unitIso := braidedUnitIso S D
  counitIso := braidedCounitIso S D
  functor_unitIso_comp _ := Core.hom_ext <| BraidedFunctor.hom_ext <| natTrans_ext fun a ↦ by
    simp only [coreCategory_comp_iso, Iso.trans_hom, BraidedFunctor.comp_hom, NatTrans.comp_app,
      braidedExtension_map_iso_hom_hom_app_of, braidedUnitIso_hom_app_iso, Iso.refl_hom,
      braidedCounitIso_hom_app_iso_hom_hom_app_of, coreCategory_id_iso, BraidedFunctor.id_hom,
      NatTrans.id_app]
    -- The first identity is typed at the object of the interpretation, which is that of its
    -- extension only after unfolding `lift`, so `simp` cannot cancel it.
    exact Category.id_comp _

end TauCeti.TensorSignature.Interpretation
