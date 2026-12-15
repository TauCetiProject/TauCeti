/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Core
public import TauCeti.CategoryTheory.Monoidal.Free.TensorSignature.Interpretation
public import TauCeti.CategoryTheory.Monoidal.Presentation.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Quotient.Monoidal.Functor
import TauCeti.CategoryTheory.Functor.Basic

/-!
# Interpretations of monoidal presentations

An interpretation of a tensor signature satisfies a family of monoidal relations when its
extension to the free monoidal category identifies each specified pair of morphisms. Such
interpretations form a full subgroupoid of the groupoid of all interpretations: a morphism
still consists of objectwise isomorphisms commuting with coupons.

`TauCeti.TensorSignature.Presented.equivModels` identifies this groupoid with the core of strong
monoidal functors out of the presented category. Its functor restricts to generators, and every
model is realized by its quotient lift. Targets may be non-strict, and neither object generators
nor coupons are required to be finite or nonempty.

The construction uses the free monoidal interpretation equivalence
`TauCeti.TensorSignature.Interpretation.equivCoreMonoidalFunctor` and the lifting of natural
isomorphisms through `CategoryTheory.Quotient`, so the monoidal comparisons are retained. It
parallels the braided statement `TauCeti.TensorSignature.PresentedBraided.equivModels`.

## References

* A. Joyal and R. Street, *The geometry of tensor calculus I*, Adv. Math. 88 (1991), §1.
* P. Selinger, *A survey of graphical languages for monoidal categories*, New Structures for
  Physics, Lecture Notes in Phys. 813 (2011), §3.1.
-/

public section

universe u v u' v'

open CategoryTheory MonoidalCategory

namespace TauCeti.TensorSignature

variable {S : TensorSignature.{u, v}} (R : HomRel S.FreeMonoidal)
  (D : Type u') [Category.{v'} D] [MonoidalCategory D]

namespace Interpretation

/-- Interpretations whose free monoidal extensions satisfy every specified relation. -/
def monoidalRelations : ObjectProperty (Interpretation S D) := fun I ↦
  ∀ ⦃X Y : S.FreeMonoidal⦄ ⦃f g : X ⟶ Y⦄, R f g →
    (FreeMonoidal.lift I.obj I.coupon).map f = (FreeMonoidal.lift I.obj I.coupon).map g

/-- The defining condition for a relation-respecting monoidal interpretation. -/
@[simp]
theorem monoidalRelations_iff (I : Interpretation S D) : monoidalRelations R D I ↔
    ∀ ⦃X Y : S.FreeMonoidal⦄ ⦃f g : X ⟶ Y⦄, R f g →
      (FreeMonoidal.lift I.obj I.coupon).map f = (FreeMonoidal.lift I.obj I.coupon).map g :=
  Iff.rfl

variable {R D} in
/-- Isomorphic interpretations satisfy the same monoidal relations. -/
theorem monoidalRelations_iff_of_hom {I J : Interpretation S D} (φ : I ⟶ J) :
    monoidalRelations R D I ↔ monoidalRelations R D J := by
  let e : FreeMonoidal.lift I.obj I.coupon ≅ FreeMonoidal.lift J.obj J.coupon :=
    MonoidalFunctor.toFunctorIso ((extension S D).map φ).iso
  simp only [monoidalRelations_iff, Functor.map_eq_map_iff_of_iso e]

instance : (monoidalRelations R D).IsClosedUnderIsomorphisms where
  of_iso e := (monoidalRelations_iff_of_hom e.hom).mp

/-- The full subgroupoid of interpretations satisfying the monoidal relations `R`. -/
abbrev MonoidalModel := (monoidalRelations R D).FullSubcategory

end Interpretation

namespace Presented

open Interpretation

/-- Restrict strong monoidal functors out of a presentation to its relation-respecting
interpretations. Coupon images are transported by the functor's actual monoidal comparisons. -/
-- Exposed to type the coupon formula at the generating-object images of this restriction.
@[expose]
noncomputable def restriction :
    Core (MonoidalFunctor (S.Presented R) D) ⥤ MonoidalModel R D :=
  (monoidalRelations R D).lift
    ((MonoidalFunctor.whiskeringLeft D (.of (quotientFunctor R))).core ⋙
      Interpretation.restriction S D)
    (fun F ↦ by
      let F' := (MonoidalFunctor.whiskeringLeft D (.of (quotientFunctor R))).core.obj F
      let e := ((counitIso S D).app F').hom.iso
      apply (exists_monoidal_quotientFunctor_comp_iso_lift_iff R _ _).mp
      exact ⟨F.of.toFunctor, inferInstance, (MonoidalFunctor.toFunctorIso e).symm,
        e.inv.hom.isMonoidal⟩)

/-- Restriction sends each object generator to its image in the target category. -/
@[simp]
theorem restriction_obj_obj (F : Core (MonoidalFunctor (S.Presented R) D)) (a : S.Obj) :
    ((restriction R D).obj F).obj.obj a = F.of.obj ((quotientFunctor R).obj (.of a)) := (rfl)

/-- Restriction transports coupon images to the interpreted boundary words using the
monoidal comparisons, without identifying a multiport boundary with a new object generator. -/
@[simp]
theorem restriction_obj_coupon
    (F : Core (MonoidalFunctor (S.Presented R) D)) (g : S.Coupon) :
    ((restriction R D).obj F).obj.coupon g =
      (FreeMonoidal.mapWordIso (quotientFunctor R ⋙ F.of.toFunctor) (S.src g)).inv ≫
        F.of.map ((quotientFunctor R).map (FreeMonoidal.coupon g)) ≫
          (FreeMonoidal.mapWordIso (quotientFunctor R ⋙ F.of.toFunctor) (S.tgt g)).hom := (rfl)

/-- The generating-object isomorphisms of a restricted morphism are its components there. -/
@[simp]
theorem restriction_map_hom_iso {F G : Core (MonoidalFunctor (S.Presented R) D)}
    (α : F ⟶ G) (a : S.Obj) :
    ((restriction R D).map α).hom.iso a =
      (MonoidalFunctor.toFunctorIso α.iso).app ((quotientFunctor R).obj (.of a)) := (rfl)

/-- Restriction to generators is fully faithful, retaining every monoidal natural isomorphism. -/
instance : (restriction R D).Full := by
  have : (Interpretation.restriction S D).Full :=
    inferInstanceAs (equivCoreMonoidalFunctor S D).inverse.Full
  unfold restriction
  infer_instance

instance : (restriction R D).Faithful := by
  have : (Interpretation.restriction S D).Faithful :=
    inferInstanceAs (equivCoreMonoidalFunctor S D).inverse.Faithful
  unfold restriction
  infer_instance

/-- Every relation-respecting interpretation is isomorphic to the restriction of its quotient
lift. -/
noncomputable def liftRestrictionIso (I : MonoidalModel R D) :
    (restriction R D).obj
      ⟨.of (lift (R := R) I.obj.obj I.obj.coupon
        ((monoidalRelations_iff R D I.obj).mp I.property))⟩ ≅ I := by
  let h := (monoidalRelations_iff R D I.obj).mp I.property
  let e := CategoryTheory.Quotient.lift.isLift (HomRel.MonoidalClosure R)
    (FreeMonoidal.lift I.obj.obj I.obj.coupon)
    (fun _ _ _ _ hfg ↦ HomRel.MonoidalClosure.map_eq h hfg)
  let F : Core (MonoidalFunctor (S.Presented R) D) :=
    ⟨.of (lift (R := R) I.obj.obj I.obj.coupon h)⟩
  let G := (MonoidalFunctor.whiskeringLeft D (.of (quotientFunctor R))).core.obj F
  -- Keep the bundled endpoints explicit so their monoidal structures are inherited from the
  -- lift and precomposition, rather than reconstructed after unfolding their underlying functors.
  let e' := @MonoidalFunctor.isoMk _ _ _ _ _ _ G.of
    ((extension S D).obj I.obj).of e
    (inferInstanceAs (NatTrans.IsMonoidal e.hom))
  exact ObjectProperty.isoMk _
    ((Interpretation.restriction S D).mapIso (Core.isoMk e') ≪≫
      ((unitIso S D).app I.obj).symm)

/-- At each generating object, the comparison of `liftRestrictionIso` is the identity. -/
@[simp]
theorem liftRestrictionIso_hom_hom_iso (I : MonoidalModel R D) (a : S.Obj) :
    (liftRestrictionIso R D I).hom.hom.iso a = Iso.refl (I.obj.obj a) := by
  -- The component is that of the quotient lift's comparison followed by the unit's inverse; both
  -- are identities by their computation lemmas.
  -- `liftRestrictionIso` is built from isomorphisms typed at the restriction of the precomposed
  -- quotient lift, which matches the endpoints stated here only after unfolding
  -- `Presented.restriction` and `ObjectProperty.lift`. Hence `simp [liftRestrictionIso]` cannot
  -- split the composite with `Iso.trans_hom` (nor can `rw`, whose motive is then ill-typed), and
  -- the computation lemmas are applied up to that definitional equality through `congrArg` and
  -- `Eq.trans`.
  ext
  refine (congrArg (_ ≫ ·) (congrArg Iso.hom (unitIso_inv_app_iso I.obj a))).trans ?_
  exact (Category.comp_id _).trans (CategoryTheory.Quotient.lift.isLift_hom _ _ _ _)

/-- At each generating object, the inverse comparison of `liftRestrictionIso` is the identity. -/
@[simp]
theorem liftRestrictionIso_inv_hom_iso (I : MonoidalModel R D) (a : S.Obj) :
    (liftRestrictionIso R D I).inv.hom.iso a = Iso.refl (I.obj.obj a) := by
  -- The component is the unit followed by the inverse of the quotient lift's comparison; both
  -- are identities by their computation lemmas.
  -- `liftRestrictionIso` is built from isomorphisms typed at the restriction of the precomposed
  -- quotient lift, which matches the endpoints stated here only after unfolding
  -- `Presented.restriction` and `ObjectProperty.lift`. Hence `simp [liftRestrictionIso]` cannot
  -- split the composite with `Iso.trans_hom` (nor can `rw`, whose motive is then ill-typed), and
  -- the computation lemmas are applied up to that definitional equality through `congrArg` and
  -- `Eq.trans`.
  ext
  refine (congrArg (· ≫ _) (congrArg Iso.hom (unitIso_hom_app_iso I.obj a))).trans ?_
  exact (Category.id_comp _).trans (CategoryTheory.Quotient.lift.isLift_inv _ _ _ _)

instance : (restriction R D).EssSurj where
  mem_essImage I := ⟨_, ⟨liftRestrictionIso R D I⟩⟩

/-- The universal property of a monoidal presentation: restriction to generators is an
equivalence between strong monoidal functors and interpretations satisfying the defining
relations, with monoidal natural isomorphisms on the functor side. -/
noncomputable def equivModels :
    Core (MonoidalFunctor (S.Presented R) D) ≌ MonoidalModel R D :=
  have : (restriction R D).IsEquivalence := { }
  (restriction R D).asEquivalence

/-- The forward functor of the model equivalence is restriction to generators. -/
@[simp]
theorem equivModels_functor : (equivModels R D).functor = restriction R D := (rfl)

end Presented

end TauCeti.TensorSignature
