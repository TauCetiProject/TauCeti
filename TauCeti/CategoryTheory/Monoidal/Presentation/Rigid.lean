/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Free.DualitySignature.Basic
public import TauCeti.CategoryTheory.Quotient.Rigid

/-!
# Rigid monoidal categories presented by generators and relations

Given a duality signature `S` and a family of typed equations `R : HomRel S.FreeRigid` between
morphisms of the free rigid monoidal category on `S`, the presented rigid monoidal category
`DualitySignature.PresentedRigid S R` is the quotient of `S.FreeRigid` by the monoidal closure
`HomRel.MonoidalClosure R`: the least congruence containing `R` and closed under whiskering on
either side. It carries the descended monoidal structure and the descended chosen duals of
`CategoryTheory.Quotient` (from `TauCeti.CategoryTheory.Quotient.Rigid`), so the right and left
duals of a class are the classes of the formal duals, with the classes of the formal evaluations
and coevaluations as pairings. Only the equations `R` are imposed beyond the axioms of a rigid
monoidal category; with `R` empty, distinct composites of coupons stay distinct, and no pivotal
identification `X ≅ Xᘁᘁ` is introduced.

An interpretation of `S` in an arbitrary (not necessarily strict) rigid monoidal category `D`
descends to a strong monoidal functor out of `S.PresentedRigid R` if and only if its extension
`FreeRigid.lift fo fc` identifies all pairs related by `R` (`PresentedRigid.lift` and
`PresentedRigid.exists_monoidal_quotientFunctor_comp_iso_lift_iff`). The descended functor sends
the chosen duals, evaluations and coevaluations of `S.PresentedRigid R` to those of `D` on the
nose (`PresentedRigid.lift_mapRightDualIso`, `PresentedRigid.lift_mapLeftDualIso`). Two strong
monoidal functors out of `S.PresentedRigid R` agreeing up to isomorphism on the generating
objects, compatibly with the coupons, are isomorphic by a monoidal natural isomorphism extending
those objectwise isomorphisms, and such a monoidal natural transformation is unique
(`PresentedRigid.monoidalNatIso` and `PresentedRigid.natTrans_ext`).

## Main definitions and results

* `TauCeti.DualitySignature.PresentedRigid S R` and `PresentedRigid.quotientFunctor R`: the rigid
  monoidal category presented by `S` and `R`, and the strict monoidal quotient functor from
  `S.FreeRigid`, which identifies the two sides of every equation of `R`
  (`PresentedRigid.sound`).
* `PresentedRigid.lift` and
  `PresentedRigid.exists_monoidal_quotientFunctor_comp_iso_lift_iff`: the universal property for
  strong monoidal functors into arbitrary rigid monoidal targets.
* `PresentedRigid.natTrans_ext` and `PresentedRigid.monoidalNatIso`: uniqueness of strong monoidal
  functors out of `S.PresentedRigid R` up to a unique monoidal natural isomorphism extending given
  isomorphisms on the generating objects.

The presentation API parallels the monoidal `TauCeti.TensorSignature.Presented` and the braided
`TauCeti.TensorSignature.PresentedBraided`, with the free rigid monoidal category
`TauCeti.DualitySignature.FreeRigid` in place of the free monoidal or braided one.

## References

* A. Joyal and R. Street, *Planar diagrams and tensor algebra*, unpublished manuscript (1988),
  §2 (autonomous tensor schemes and the free autonomous category).
* P. Selinger, *A survey of graphical languages for monoidal categories*, New Structures for
  Physics, Lecture Notes in Phys. 813 (2011), §4.1.
-/

public section

universe u v u' v'

open CategoryTheory MonoidalCategory

namespace TauCeti.DualitySignature

variable (S : DualitySignature.{u, v})

/-- The rigid monoidal category presented by a duality signature `S` and a family of typed
equations `R` between morphisms of `S.FreeRigid`: the quotient of `S.FreeRigid` by the least
congruence containing `R` and closed under whiskering on either side. Its objects are the formal
rigid objects in the generating objects of `S`, and its chosen duals are the classes of the
formal duals. -/
abbrev PresentedRigid (R : HomRel S.FreeRigid) : Type u :=
  CategoryTheory.Quotient (HomRel.MonoidalClosure R)

namespace PresentedRigid

variable {S}

/-- The quotient functor from the free rigid monoidal category on `S` onto the rigid monoidal
category presented by `S` and `R`. It is strict monoidal for the descended monoidal structure and
sends chosen duals to chosen duals. -/
abbrev quotientFunctor (R : HomRel S.FreeRigid) : S.FreeRigid ⥤ S.PresentedRigid R :=
  CategoryTheory.Quotient.functor _

variable {R : HomRel S.FreeRigid}

/-- Every defining equation in `R` holds in `S.PresentedRigid R`. -/
theorem sound {X Y : S.FreeRigid} {f g : X ⟶ Y} (h : R f g) :
    (quotientFunctor R).map f = (quotientFunctor R).map g :=
  CategoryTheory.Quotient.sound _ (.of h)

section Lift

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [RigidCategory D]
  (fo : S.Obj → D)
  (fc : ∀ g : S.Coupon, RigidObject.eval fo (S.src g) ⟶ RigidObject.eval fo (S.tgt g))
  (h : ∀ ⦃X Y : S.FreeRigid⦄ ⦃f g : X ⟶ Y⦄, R f g →
    (FreeRigid.lift fo fc).map f = (FreeRigid.lift fo fc).map g)

-- Exposed so that the object part reduces on `𝟙_`, `⊗` and the chosen duals, allowing `lift_ε`,
-- `lift_η`, `lift_μ` and `lift_δ` to be stated directly against `𝟙 _`, matching
-- `FreeRigid.lift`.
/-- The strong monoidal functor out of `S.PresentedRigid R` determined by object images `fo` and
coupon images `fc` when `FreeRigid.lift fo fc` respects every equation in `R`. -/
@[expose] def lift : S.PresentedRigid R ⥤ D :=
  CategoryTheory.Quotient.lift _ (FreeRigid.lift fo fc) fun _ _ _ _ hfg ↦
    HomRel.MonoidalClosure.map_eq h hfg

/-- `lift fo fc h` is strong monoidal, with identity unit comparison and tensorator. -/
instance : (lift fo fc h).Monoidal :=
  CategoryTheory.Quotient.liftMonoidal _ _

/-- Restricting `lift fo fc h` along `quotientFunctor R` recovers `FreeRigid.lift fo fc`. -/
theorem quotientFunctor_comp_lift : quotientFunctor R ⋙ lift fo fc h = FreeRigid.lift fo fc :=
  CategoryTheory.Quotient.lift_spec _ _ _

/-- On quotient objects, `lift fo fc h` agrees with `FreeRigid.lift fo fc`. -/
@[simp]
theorem lift_obj (X : S.FreeRigid) :
    (lift fo fc h).obj ((quotientFunctor R).obj X) = (FreeRigid.lift fo fc).obj X :=
  (rfl)

/-- `lift fo fc h` preserves tensor products of objects strictly. -/
@[simp]
theorem lift_obj_tensor (X Y : S.PresentedRigid R) :
    (lift fo fc h).obj (X ⊗ Y) = (lift fo fc h).obj X ⊗ (lift fo fc h).obj Y := rfl

/-- `lift fo fc h` preserves the tensor unit strictly. -/
@[simp]
theorem lift_obj_tensorUnit : (lift fo fc h).obj (𝟙_ (S.PresentedRigid R)) = 𝟙_ D := rfl

/-- `lift fo fc h` sends the chosen right dual to the chosen right dual of `D`. -/
@[simp]
theorem lift_obj_rightDual (X : S.PresentedRigid R) :
    (lift fo fc h).obj Xᘁ = ((lift fo fc h).obj X)ᘁ := rfl

/-- `lift fo fc h` sends the chosen left dual to the chosen left dual of `D`. -/
@[simp]
theorem lift_obj_leftDual (X : S.PresentedRigid R) :
    (lift fo fc h).obj (ᘁX) = ᘁ((lift fo fc h).obj X) := rfl

/-- On quotient morphisms, `lift fo fc h` agrees with `FreeRigid.lift fo fc`. -/
@[simp]
theorem lift_map {X Y : S.FreeRigid} (f : X ⟶ Y) :
    (lift fo fc h).map ((quotientFunctor R).map f) = (FreeRigid.lift fo fc).map f :=
  (rfl)

/-- `lift fo fc h` preserves left whiskering strictly. -/
@[simp]
theorem lift_map_whiskerLeft (X : S.PresentedRigid R) {Y₁ Y₂ : S.PresentedRigid R}
    (f : Y₁ ⟶ Y₂) :
    (lift fo fc h).map (X ◁ f) = (lift fo fc h).obj X ◁ (lift fo fc h).map f := by
  obtain ⟨f, rfl⟩ := (quotientFunctor R).map_surjective f
  exact FreeRigid.lift_map_whiskerLeft fo fc X.as f

/-- `lift fo fc h` preserves right whiskering strictly. -/
@[simp]
theorem lift_map_whiskerRight {X₁ X₂ : S.PresentedRigid R} (f : X₁ ⟶ X₂)
    (Y : S.PresentedRigid R) :
    (lift fo fc h).map (f ▷ Y) = (lift fo fc h).map f ▷ (lift fo fc h).obj Y := by
  obtain ⟨f, rfl⟩ := (quotientFunctor R).map_surjective f
  exact FreeRigid.lift_map_whiskerRight fo fc f Y.as

/-- `lift fo fc h` preserves tensor products of morphisms strictly. -/
@[simp]
theorem lift_map_tensorHom {X₁ Y₁ X₂ Y₂ : S.PresentedRigid R} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (lift fo fc h).map (f ⊗ₘ g) = (lift fo fc h).map f ⊗ₘ (lift fo fc h).map g := by
  obtain ⟨f, rfl⟩ := (quotientFunctor R).map_surjective f
  obtain ⟨g, rfl⟩ := (quotientFunctor R).map_surjective g
  exact (congrArg (lift fo fc h).map (CategoryTheory.Quotient.map_tensorHom_map f g)).trans
    (FreeRigid.lift_map_tensorHom fo fc f g)

/-- `lift fo fc h` sends the forward associator to the forward associator of `D`. -/
@[simp]
theorem lift_map_associator_hom (X Y Z : S.PresentedRigid R) :
    (lift fo fc h).map (α_ X Y Z).hom =
      (α_ ((lift fo fc h).obj X) ((lift fo fc h).obj Y) ((lift fo fc h).obj Z)).hom :=
  FreeRigid.lift_map_associator_hom fo fc X.as Y.as Z.as

/-- `lift fo fc h` sends the inverse associator to the inverse associator of `D`. -/
@[simp]
theorem lift_map_associator_inv (X Y Z : S.PresentedRigid R) :
    (lift fo fc h).map (α_ X Y Z).inv =
      (α_ ((lift fo fc h).obj X) ((lift fo fc h).obj Y) ((lift fo fc h).obj Z)).inv :=
  FreeRigid.lift_map_associator_inv fo fc X.as Y.as Z.as

/- The unitor lemmas are not `@[simp]`, matching `FreeRigid.lift`. -/

/-- `lift fo fc h` sends the forward left unitor to the forward left unitor of `D`. -/
theorem lift_map_leftUnitor_hom (X : S.PresentedRigid R) :
    (lift fo fc h).map (λ_ X).hom = (λ_ ((lift fo fc h).obj X)).hom :=
  FreeRigid.lift_map_leftUnitor_hom fo fc X.as

/-- `lift fo fc h` sends the inverse left unitor to the inverse left unitor of `D`. -/
theorem lift_map_leftUnitor_inv (X : S.PresentedRigid R) :
    (lift fo fc h).map (λ_ X).inv = (λ_ ((lift fo fc h).obj X)).inv :=
  FreeRigid.lift_map_leftUnitor_inv fo fc X.as

/-- `lift fo fc h` sends the forward right unitor to the forward right unitor of `D`. -/
theorem lift_map_rightUnitor_hom (X : S.PresentedRigid R) :
    (lift fo fc h).map (ρ_ X).hom = (ρ_ ((lift fo fc h).obj X)).hom :=
  FreeRigid.lift_map_rightUnitor_hom fo fc X.as

/-- `lift fo fc h` sends the inverse right unitor to the inverse right unitor of `D`. -/
theorem lift_map_rightUnitor_inv (X : S.PresentedRigid R) :
    (lift fo fc h).map (ρ_ X).inv = (ρ_ ((lift fo fc h).obj X)).inv :=
  FreeRigid.lift_map_rightUnitor_inv fo fc X.as

/-- `lift fo fc h` sends the evaluation of the chosen right dual to that of `D`. -/
@[simp]
theorem lift_map_evaluation_rightDual (X : S.PresentedRigid R) :
    (lift fo fc h).map (ε_ X Xᘁ) = ε_ ((lift fo fc h).obj X) ((lift fo fc h).obj X)ᘁ :=
  FreeRigid.lift_map_evaluation_rightDual fo fc X.as

/-- `lift fo fc h` sends the coevaluation of the chosen right dual to that of `D`. -/
@[simp]
theorem lift_map_coevaluation_rightDual (X : S.PresentedRigid R) :
    (lift fo fc h).map (η_ X Xᘁ) = η_ ((lift fo fc h).obj X) ((lift fo fc h).obj X)ᘁ :=
  FreeRigid.lift_map_coevaluation_rightDual fo fc X.as

/-- `lift fo fc h` sends the evaluation of the chosen left dual to that of `D`. -/
@[simp]
theorem lift_map_evaluation_leftDual (X : S.PresentedRigid R) :
    (lift fo fc h).map (ε_ (ᘁX) X) = ε_ (ᘁ((lift fo fc h).obj X)) ((lift fo fc h).obj X) :=
  FreeRigid.lift_map_evaluation_leftDual fo fc X.as

/-- `lift fo fc h` sends the coevaluation of the chosen left dual to that of `D`. -/
@[simp]
theorem lift_map_coevaluation_leftDual (X : S.PresentedRigid R) :
    (lift fo fc h).map (η_ (ᘁX) X) = η_ (ᘁ((lift fo fc h).obj X)) ((lift fo fc h).obj X) :=
  FreeRigid.lift_map_coevaluation_leftDual fo fc X.as

/-- The unit morphism of `lift fo fc h` is the identity. -/
@[simp]
theorem lift_ε : Functor.LaxMonoidal.ε (lift fo fc h) = 𝟙 _ :=
  (CategoryTheory.Quotient.lift_ε _ _).trans (FreeRigid.lift_ε fo fc)

/-- The counit morphism of `lift fo fc h` is the identity. -/
@[simp]
theorem lift_η : Functor.OplaxMonoidal.η (lift fo fc h) = 𝟙 _ :=
  (CategoryTheory.Quotient.lift_η _ _).trans (FreeRigid.lift_η fo fc)

/-- The tensorator of `lift fo fc h` is the identity. -/
@[simp]
theorem lift_μ (X Y : S.PresentedRigid R) : Functor.LaxMonoidal.μ (lift fo fc h) X Y = 𝟙 _ :=
  (CategoryTheory.Quotient.lift_μ _ _ X.as Y.as).trans (FreeRigid.lift_μ fo fc X.as Y.as)

/-- The inverse tensorator of `lift fo fc h` is the identity. -/
@[simp]
theorem lift_δ (X Y : S.PresentedRigid R) : Functor.OplaxMonoidal.δ (lift fo fc h) X Y = 𝟙 _ :=
  (CategoryTheory.Quotient.lift_δ _ _ X.as Y.as).trans (FreeRigid.lift_δ fo fc X.as Y.as)

/-- The comparison between the image of the chosen right dual under `lift fo fc h` and the chosen
right dual of the image is the identity: `lift fo fc h` preserves chosen right duals on the
nose. -/
@[simp]
theorem lift_mapRightDualIso (X : S.PresentedRigid R) :
    (lift fo fc h).mapRightDualIso X = Iso.refl _ := by
  ext
  refine ExactPairing.rightHom_ext (X := (lift fo fc h).obj X) ?_
  rw [Functor.mapRightDualIso_hom_whiskerRight_evaluation]
  simp

/-- The comparison between the image of the chosen left dual under `lift fo fc h` and the chosen
left dual of the image is the identity: `lift fo fc h` preserves chosen left duals on the
nose. -/
@[simp]
theorem lift_mapLeftDualIso (X : S.PresentedRigid R) :
    (lift fo fc h).mapLeftDualIso X = Iso.refl _ := by
  ext
  refine ExactPairing.leftDualHom_ext (Y := (lift fo fc h).obj X) ?_
  rw [Functor.whiskerLeft_mapLeftDualIso_hom_evaluation]
  simp

end Lift

/-- An interpretation `(fo, fc)` of `S` in a rigid monoidal category `D` factors through
`quotientFunctor R` as a strong monoidal functor, up to monoidal natural isomorphism, if and only
if `FreeRigid.lift fo fc` identifies every pair of morphisms related by `R`. -/
theorem exists_monoidal_quotientFunctor_comp_iso_lift_iff (R : HomRel S.FreeRigid)
    {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [RigidCategory D]
    (fo : S.Obj → D)
    (fc : ∀ g : S.Coupon, RigidObject.eval fo (S.src g) ⟶ RigidObject.eval fo (S.tgt g)) :
    (∃ (G : S.PresentedRigid R ⥤ D) (_ : G.Monoidal)
      (e : quotientFunctor R ⋙ G ≅ FreeRigid.lift fo fc), NatTrans.IsMonoidal e.hom) ↔
      ∀ ⦃X Y : S.FreeRigid⦄ ⦃f g : X ⟶ Y⦄, R f g →
        (FreeRigid.lift fo fc).map f = (FreeRigid.lift fo fc).map g := by
  constructor
  · rintro ⟨G, _, e, _⟩ X Y f g hfg
    rw [← cancel_epi (e.hom.app X), ← e.hom.naturality, ← e.hom.naturality,
      Functor.comp_map, Functor.comp_map, sound hfg]
  · intro hR
    exact ⟨lift fo fc hR, inferInstance,
      CategoryTheory.Quotient.lift.isLift _ (FreeRigid.lift fo fc) _,
      inferInstanceAs (NatTrans.IsMonoidal
        (CategoryTheory.Quotient.lift.isLift _ (FreeRigid.lift fo fc) _).hom)⟩

section Uniqueness

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

/-- A monoidal natural transformation between strong monoidal functors out of
`S.PresentedRigid R` is determined by its components at the generating objects. -/
theorem natTrans_ext {F G : S.PresentedRigid R ⥤ D} [F.Monoidal] [G.Monoidal] {α β : F ⟶ G}
    [NatTrans.IsMonoidal α] [NatTrans.IsMonoidal β]
    (h : ∀ a, α.app ((quotientFunctor R).obj (.of a)) = β.app ((quotientFunctor R).obj (.of a))) :
    α = β :=
  CategoryTheory.Quotient.natTrans_ext _ _
    (FreeRigid.natTrans_ext (α := Functor.whiskerLeft (quotientFunctor R) α)
      (β := Functor.whiskerLeft (quotientFunctor R) β) h)

variable (F G : S.PresentedRigid R ⥤ D) [F.Monoidal] [G.Monoidal]
  (e : ∀ a, F.obj ((quotientFunctor R).obj (.of a)) ≅ G.obj ((quotientFunctor R).obj (.of a)))

/-- Two strong monoidal functors out of `S.PresentedRigid R` that agree up to isomorphisms `e` on
the generating objects, compatibly with every coupon via `FreeRigid.wordIso`, are isomorphic by a
monoidal natural isomorphism extending `e`. At a dual, its component is the mate of the inverse of
the component at the object. -/
def monoidalNatIso
    (he : ∀ g, F.map ((quotientFunctor R).map (FreeRigid.coupon g)) ≫
        (FreeRigid.wordIso (quotientFunctor R ⋙ F) (quotientFunctor R ⋙ G) e (S.tgt g)).hom =
      (FreeRigid.wordIso (quotientFunctor R ⋙ F) (quotientFunctor R ⋙ G) e (S.src g)).hom ≫
        G.map ((quotientFunctor R).map (FreeRigid.coupon g))) :
    F ≅ G :=
  CategoryTheory.Quotient.natIsoLift _ (FreeRigid.monoidalNatIso he)

variable {F G e}
  (he : ∀ g, F.map ((quotientFunctor R).map (FreeRigid.coupon g)) ≫
      (FreeRigid.wordIso (quotientFunctor R ⋙ F) (quotientFunctor R ⋙ G) e (S.tgt g)).hom =
    (FreeRigid.wordIso (quotientFunctor R ⋙ F) (quotientFunctor R ⋙ G) e (S.src g)).hom ≫
      G.map ((quotientFunctor R).map (FreeRigid.coupon g)))

/-- Component of `(monoidalNatIso F G e he).hom` at a quotient object. -/
@[simp]
theorem monoidalNatIso_hom_app (X : S.FreeRigid) :
    (monoidalNatIso F G e he).hom.app ((quotientFunctor R).obj X) =
      (FreeRigid.wordIso (quotientFunctor R ⋙ F) (quotientFunctor R ⋙ G) e X.as).hom :=
  FreeRigid.monoidalNatIso_hom_app he X

/-- Component of `(monoidalNatIso F G e he).inv` at a quotient object. -/
@[simp]
theorem monoidalNatIso_inv_app (X : S.FreeRigid) :
    (monoidalNatIso F G e he).inv.app ((quotientFunctor R).obj X) =
      (FreeRigid.wordIso (quotientFunctor R ⋙ F) (quotientFunctor R ⋙ G) e X.as).inv :=
  (Iso.inv_eq_inv ((monoidalNatIso F G e he).app _) _).mpr (monoidalNatIso_hom_app he X)

/-- At a generating object `of a`, `(monoidalNatIso F G e he).hom` equals `(e a).hom`. -/
theorem monoidalNatIso_hom_app_of (a : S.Obj) :
    (monoidalNatIso F G e he).hom.app ((quotientFunctor R).obj (.of a)) = (e a).hom :=
  FreeRigid.monoidalNatIso_hom_app_of he a

/-- At a generating object `of a`, `(monoidalNatIso F G e he).inv` equals `(e a).inv`. -/
theorem monoidalNatIso_inv_app_of (a : S.Obj) :
    (monoidalNatIso F G e he).inv.app ((quotientFunctor R).obj (.of a)) = (e a).inv :=
  (Iso.inv_eq_inv ((monoidalNatIso F G e he).app _) (e a)).mpr (monoidalNatIso_hom_app_of he a)

/-- `(monoidalNatIso F G e he).hom` is a monoidal natural transformation. -/
instance : NatTrans.IsMonoidal (monoidalNatIso F G e he).hom :=
  inferInstanceAs (NatTrans.IsMonoidal
    (CategoryTheory.Quotient.natTransLift _ (FreeRigid.monoidalNatIso he).hom))

end Uniqueness

end PresentedRigid

end TauCeti.DualitySignature
