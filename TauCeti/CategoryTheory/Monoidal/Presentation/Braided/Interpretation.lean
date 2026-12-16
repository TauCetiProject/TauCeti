/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Presentation.Braided
public import TauCeti.CategoryTheory.Quotient.Braided.Functor
public import TauCeti.CategoryTheory.Monoidal.Free.TensorSignature.Braided.Interpretation
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Interpretations of braided presentations

An interpretation of a tensor signature satisfies a family of braided relations when its
extension to the free braided category identifies each specified pair of morphisms. Such
interpretations form a full subgroupoid of the groupoid of all interpretations: a morphism
still consists of objectwise isomorphisms commuting with coupons.

`PresentedBraided.equivModels` identifies this groupoid with the core of strong braided
functors out of the presented category. Its functor restricts to generators, and every model
is realized by its quotient lift. Targets may be non-strict, and neither object
generators nor coupons are required to be finite or nonempty.

The construction uses the free braided interpretation equivalence and the lifting of natural
isomorphisms through `CategoryTheory.Quotient`, so the monoidal comparisons are retained.

## References

* A. Joyal and R. Street, *The geometry of tensor calculus I*, Adv. Math. 88 (1991), §§1, 3.
* P. Selinger, *A survey of graphical languages for monoidal categories*, New Structures for
  Physics, Lecture Notes in Phys. 813 (2011), §3.3.
-/

public section

universe u v u' v'

open CategoryTheory MonoidalCategory

namespace TauCeti.TensorSignature

variable {S : TensorSignature.{u, v}} (R : HomRel S.FreeBraided)
  (D : Type u') [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]

namespace Interpretation

/-- Interpretations whose free braided extensions satisfy every specified relation. -/
def braidedRelations : ObjectProperty (Interpretation S D) := fun I ↦
  ∀ ⦃X Y : S.FreeBraided⦄ ⦃f g : X ⟶ Y⦄, R f g →
    (FreeBraided.lift I.obj I.coupon).map f = (FreeBraided.lift I.obj I.coupon).map g

/-- The defining condition for a relation-respecting braided interpretation. -/
@[simp]
theorem braidedRelations_iff (I : Interpretation S D) : braidedRelations R D I ↔
    ∀ ⦃X Y : S.FreeBraided⦄ ⦃f g : X ⟶ Y⦄, R f g →
      (FreeBraided.lift I.obj I.coupon).map f = (FreeBraided.lift I.obj I.coupon).map g := Iff.rfl

variable {R D} in
/-- Isomorphic interpretations satisfy the same braided relations. -/
theorem braidedRelations_iff_of_hom {I J : Interpretation S D} (φ : I ⟶ J) :
    braidedRelations R D I ↔ braidedRelations R D J := by
  let e : FreeBraided.lift I.obj I.coupon ≅ FreeBraided.lift J.obj J.coupon :=
    BraidedFunctor.toFunctorIso ((braidedExtension S D).map φ).iso
  constructor
  · intro h X Y f g hfg
    rw [← NatIso.naturality_1 e f, ← NatIso.naturality_1 e g]
    rw [(braidedRelations_iff R D I).mp h hfg]
  · intro h X Y f g hfg
    rw [← NatIso.naturality_2 e f, ← NatIso.naturality_2 e g]
    rw [(braidedRelations_iff R D J).mp h hfg]

/-- The full subgroupoid of interpretations satisfying the braided relations `R`. -/
abbrev BraidedModel := (braidedRelations R D).FullSubcategory

end Interpretation

namespace PresentedBraided

open Interpretation

/-- Restrict strong braided functors out of a presentation to its relation-respecting
interpretations. Coupon images are transported by the functor's actual monoidal comparisons. -/
-- Exposed to type the coupon formula at the generating-object images of this restriction.
@[expose]
noncomputable def restriction :
    Core (BraidedFunctor (S.PresentedBraided R) D) ⥤ BraidedModel R D :=
  (braidedRelations R D).lift
    ((BraidedFunctor.whiskeringLeft (.of (quotientFunctor R)) D).core ⋙ braidedRestriction S D)
    (fun F ↦ by
      let F' := (BraidedFunctor.whiskeringLeft (.of (quotientFunctor R)) D).core.obj F
      let e := ((braidedCounitIso S D).app F').hom.iso
      apply (exists_braided_quotientFunctor_comp_iso_lift_iff R _ _).mp
      exact ⟨F.of.toFunctor, inferInstance, (BraidedFunctor.toFunctorIso e).symm,
        e.inv.isMonoidal⟩)

/-- Restriction sends each object generator to its image in the target category. -/
@[simp]
theorem restriction_obj_obj (F : Core (BraidedFunctor (S.PresentedBraided R) D)) (a : S.Obj) :
    ((restriction R D).obj F).obj.obj a = F.of.obj ((quotientFunctor R).obj (.of a)) := rfl

/-- Restriction transports coupon images to the interpreted boundary words using the
monoidal comparisons, without identifying a multiport boundary with a new object generator. -/
@[simp]
theorem restriction_obj_coupon
    (F : Core (BraidedFunctor (S.PresentedBraided R) D)) (g : S.Coupon) :
    ((restriction R D).obj F).obj.coupon g =
      (FreeBraided.mapWordIso (quotientFunctor R ⋙ F.of.toFunctor) (S.src g)).inv ≫
        F.of.map ((quotientFunctor R).map (FreeBraided.coupon g)) ≫
          (FreeBraided.mapWordIso (quotientFunctor R ⋙ F.of.toFunctor) (S.tgt g)).hom := (rfl)

/-- The generating-object isomorphisms of a restricted morphism are its components there. -/
@[simp]
theorem restriction_map_hom_iso {F G : Core (BraidedFunctor (S.PresentedBraided R) D)}
    (α : F ⟶ G) (a : S.Obj) :
    ((restriction R D).map α).hom.iso a =
      (BraidedFunctor.toFunctorIso α.iso).app ((quotientFunctor R).obj (.of a)) := rfl

/-- Restriction to generators is fully faithful, retaining every monoidal natural isomorphism. -/
instance : (restriction R D).Full := by
  have : (braidedRestriction S D).Full :=
    inferInstanceAs (equivCoreBraidedFunctor S D).inverse.Full
  unfold restriction
  infer_instance

instance : (restriction R D).Faithful := by
  have : (braidedRestriction S D).Faithful :=
    inferInstanceAs (equivCoreBraidedFunctor S D).inverse.Faithful
  unfold restriction
  infer_instance

/-- Every relation-respecting interpretation is isomorphic to the restriction of its quotient
lift. -/
noncomputable def liftRestrictionIso (I : BraidedModel R D) :
    (restriction R D).obj
      ⟨.of (lift (R := R) I.obj.obj I.obj.coupon
        ((braidedRelations_iff R D I.obj).mp I.property))⟩ ≅ I := by
  let h := (braidedRelations_iff R D I.obj).mp I.property
  let e := CategoryTheory.Quotient.lift.isLift (HomRel.MonoidalClosure R)
    (FreeBraided.lift I.obj.obj I.obj.coupon)
    (fun _ _ _ _ hfg ↦ HomRel.MonoidalClosure.map_eq h hfg)
  let F : Core (BraidedFunctor (S.PresentedBraided R) D) :=
    ⟨.of (lift (R := R) I.obj.obj I.obj.coupon h)⟩
  let G := (BraidedFunctor.whiskeringLeft (.of (quotientFunctor R)) D).core.obj F
  -- Keep the bundled endpoints explicit so their monoidal structures are inherited from the
  -- lift and precomposition, rather than reconstructed after unfolding their underlying functors.
  let e' := @BraidedFunctor.isoMk _ _ _ _ _ _ _ _ G.of
    ((braidedExtension S D).obj I.obj).of e
    (inferInstanceAs (NatTrans.IsMonoidal e.hom))
  exact ObjectProperty.isoMk _
    ((braidedRestriction S D).mapIso (Core.isoMk e') ≪≫
      ((braidedUnitIso S D).app I.obj).symm)

instance : (restriction R D).EssSurj where
  mem_essImage I := ⟨_, ⟨liftRestrictionIso R D I⟩⟩

/-- The universal property of a braided presentation: restriction to generators is an
equivalence between strong braided functors and interpretations satisfying the defining
relations, with monoidal natural isomorphisms on the functor side. -/
noncomputable def equivModels :
    Core (BraidedFunctor (S.PresentedBraided R) D) ≌ BraidedModel R D :=
  have : (restriction R D).IsEquivalence := { }
  (restriction R D).asEquivalence

/-- The forward functor of the model equivalence is restriction to generators. -/
@[simp]
theorem equivModels_functor : (equivModels R D).functor = restriction R D := (rfl)

end PresentedBraided

end TauCeti.TensorSignature
