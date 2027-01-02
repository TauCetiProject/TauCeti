/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Free.TensorSignature.Substitution
public import TauCeti.CategoryTheory.Quotient.Monoidal

/-!
# Monoidal categories presented by generators and relations

A *presentation* of a monoidal category consists of a tensor signature `S` (generating objects,
and generating morphisms, or coupons, between tensor words in them) together with a family
`R : HomRel S.FreeMonoidal` of typed equations between morphisms of the free monoidal category
on `S`. The monoidal category `S.Presented R` it presents is the quotient of
`TauCeti.TensorSignature.FreeMonoidal S` by the least congruence which contains `R` and is
compatible with the monoidal structure: the quotient category by the monoidal closure
`HomRel.MonoidalClosure R`, with the monoidal structure descended to it. Only the equations `R`
are imposed beyond the axioms of a monoidal category; with `R` empty, distinct composites of
coupons stay distinct.

Its universal property is that of the free monoidal category restricted to the interpretations
satisfying the equations: a choice of images of the generating objects and coupons in an
arbitrary (not necessarily strict) monoidal category `D` whose induced strong monoidal functor
`TauCeti.TensorSignature.FreeMonoidal.lift` identifies the two sides of every equation of `R`
factors through a strong monoidal functor `S.Presented R ⥤ D`, which is unique up to a unique
monoidal natural isomorphism extending given isomorphisms on the generating objects.

Presentations are functorial in substitutions. A substitution
`σ : TensorSignature.Substitution S T`, replacing generating objects by tensor expressions and
coupons by morphism expressions, descends to a strict monoidal functor
`Presented.mapSubst σ h : S.Presented R ⥤ T.Presented R'` as soon as it sends the two sides of
every equation of `R` to morphisms identified in `T.Presented R'`. The descended functors inherit
the identity and composition laws of the induced functors `Substitution.toFunctor` between free
monoidal categories.

## Main definitions and results

* `TauCeti.TensorSignature.Presented S R`: the monoidal category presented by `S` and `R`, and
  `TauCeti.TensorSignature.Presented.quotientFunctor R` the strict monoidal quotient functor from
  the free monoidal category, which identifies the two sides of every equation of `R`
  (`TauCeti.TensorSignature.Presented.sound`).
* `TauCeti.TensorSignature.Presented.lift fo fc h`: the strong monoidal functor determined by the
  images `fo` of the generating objects and `fc` of the coupons satisfying the equations, with
  computation rules `TauCeti.TensorSignature.Presented.lift_obj` and
  `TauCeti.TensorSignature.Presented.lift_map`, and the factorization
  `TauCeti.TensorSignature.Presented.quotientFunctor_comp_lift`, and the strictness rules such as
  `TauCeti.TensorSignature.Presented.lift_map_whiskerLeft`;
  `TauCeti.TensorSignature.Presented.exists_monoidal_quotientFunctor_comp_iso_lift_iff`: an
  interpretation descends to the presented category exactly when its free lift satisfies `R`.
* `TauCeti.TensorSignature.Presented.monoidalNatIso`: two strong monoidal functors out of
  `S.Presented R` agreeing up to isomorphism on the generating objects, compatibly with the
  coupons, are monoidally naturally isomorphic.
* `TauCeti.TensorSignature.Presented.natTrans_ext`: monoidal natural transformations between lax
  monoidal functors are determined on generators if the source's unit comparison and tensorators
  with a generator on the right are epimorphisms.
* `TauCeti.TensorSignature.Presented.mapSubst σ h`: the strict monoidal functor between
  presented monoidal categories induced by a substitution `σ` respecting the equations, with
  `TauCeti.TensorSignature.Presented.quotientFunctor_comp_mapSubst`, and its functoriality
  `TauCeti.TensorSignature.Presented.mapSubst_id` and
  `TauCeti.TensorSignature.Presented.mapSubst_comp`.

## References

* A. Joyal and R. Street, *The geometry of tensor calculus I*, Adv. Math. 88 (1991), §1
  (free monoidal categories on tensor schemes; presentations are their quotients).
-/

public section

universe u v u' v' u'' v''

open CategoryTheory MonoidalCategory

namespace TauCeti.TensorSignature

variable (S : TensorSignature.{u, v}) (R : HomRel S.FreeMonoidal)

/-- The monoidal category presented by the tensor signature `S` and the equations `R` between
morphisms of the free monoidal category on `S`: the quotient of the free monoidal category by the
least monoidal congruence containing `R`. Its objects are the tensor words in the generating
objects of `S`. -/
abbrev Presented : Type u :=
  CategoryTheory.Quotient (HomRel.MonoidalClosure R)

namespace Presented

variable {S}

/-- The quotient functor from the free monoidal category on `S` onto the monoidal category
presented by `S` and `R`. It is strict monoidal for the descended monoidal structure. -/
abbrev quotientFunctor : S.FreeMonoidal ⥤ S.Presented R :=
  CategoryTheory.Quotient.functor _

variable {R}

/-- The equations `R` hold in the presented monoidal category. -/
theorem sound {X Y : S.FreeMonoidal} {f g : X ⟶ Y} (h : R f g) :
    (quotientFunctor R).map f = (quotientFunctor R).map g :=
  CategoryTheory.Quotient.sound _ (.of h)

section Lift

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] (fo : S.Obj → D)
  (fc : ∀ g : S.Coupon,
    FreeMonoidalCategory.projectObj fo (S.src g) ⟶ FreeMonoidalCategory.projectObj fo (S.tgt g))
  (h : ∀ ⦃X Y : S.FreeMonoidal⦄ ⦃f g : X ⟶ Y⦄, R f g →
    (FreeMonoidal.lift fo fc).map f = (FreeMonoidal.lift fo fc).map g)

/-- The functor out of the monoidal category presented by `S` and `R` determined by the images
`fo` of the generating objects and `fc` of the coupons, provided the induced interpretation of the
free monoidal category satisfies the equations `R`. It is strong monoidal, with identity
tensorator and unit comparison. -/
-- The body is exposed so that the object part reduces, as for `FreeMonoidal.lift`: the statements
-- of `lift_ε` and its companions only typecheck once objects of the form `(lift fo fc h).obj X`
-- reduce to the corresponding tensor products in `D`.
@[expose] def lift : S.Presented R ⥤ D :=
  CategoryTheory.Quotient.lift _ (FreeMonoidal.lift fo fc) fun _ _ _ _ hfg ↦
    HomRel.MonoidalClosure.map_eq h hfg

instance : (lift fo fc h).Monoidal :=
  CategoryTheory.Quotient.liftMonoidal _ _

/-- The functor `lift fo fc h` restricts along the quotient functor to the interpretation
`FreeMonoidal.lift fo fc` of the free monoidal category. -/
theorem quotientFunctor_comp_lift : quotientFunctor R ⋙ lift fo fc h = FreeMonoidal.lift fo fc :=
  CategoryTheory.Quotient.lift_spec _ _ _

@[simp]
theorem lift_obj (X : S.FreeMonoidal) :
    (lift fo fc h).obj ((quotientFunctor R).obj X) = (FreeMonoidal.lift fo fc).obj X :=
  (rfl)

@[simp]
theorem lift_map {X Y : S.FreeMonoidal} (f : X ⟶ Y) :
    (lift fo fc h).map ((quotientFunctor R).map f) = (FreeMonoidal.lift fo fc).map f :=
  (rfl)

@[simp]
theorem lift_ε : Functor.LaxMonoidal.ε (lift fo fc h) = 𝟙 _ :=
  (CategoryTheory.Quotient.lift_ε _ _).trans (FreeMonoidal.lift_ε fo fc)

@[simp]
theorem lift_η : Functor.OplaxMonoidal.η (lift fo fc h) = 𝟙 _ :=
  (CategoryTheory.Quotient.lift_η _ _).trans (FreeMonoidal.lift_η fo fc)

@[simp]
theorem lift_μ (X Y : S.Presented R) : Functor.LaxMonoidal.μ (lift fo fc h) X Y = 𝟙 _ :=
  (CategoryTheory.Quotient.lift_μ _ _ X.as Y.as).trans (FreeMonoidal.lift_μ fo fc X.as Y.as)

@[simp]
theorem lift_δ (X Y : S.Presented R) : Functor.OplaxMonoidal.δ (lift fo fc h) X Y = 𝟙 _ :=
  (CategoryTheory.Quotient.lift_δ _ _ X.as Y.as).trans (FreeMonoidal.lift_δ fo fc X.as Y.as)

/-- `lift fo fc h` preserves left whiskering strictly. -/
@[simp]
theorem lift_map_whiskerLeft (X : S.Presented R) {Y₁ Y₂ : S.Presented R} (f : Y₁ ⟶ Y₂) :
    (lift fo fc h).map (X ◁ f) = (lift fo fc h).obj X ◁ (lift fo fc h).map f := by
  obtain ⟨f, rfl⟩ := (quotientFunctor R).map_surjective f
  exact (congrArg (lift fo fc h).map (CategoryTheory.Quotient.whiskerLeft_map _ _)).trans
    (FreeMonoidal.lift_map_whiskerLeft fo fc X.as f)

/-- `lift fo fc h` preserves right whiskering strictly. -/
@[simp]
theorem lift_map_whiskerRight {X₁ X₂ : S.Presented R} (f : X₁ ⟶ X₂) (Y : S.Presented R) :
    (lift fo fc h).map (f ▷ Y) = (lift fo fc h).map f ▷ (lift fo fc h).obj Y := by
  obtain ⟨f, rfl⟩ := (quotientFunctor R).map_surjective f
  exact (congrArg (lift fo fc h).map (CategoryTheory.Quotient.map_whiskerRight _ _)).trans
    (FreeMonoidal.lift_map_whiskerRight fo fc f Y.as)

/-- `lift fo fc h` sends the forward associator to the forward associator. -/
@[simp]
theorem lift_map_associator_hom (X Y Z : S.Presented R) :
    (lift fo fc h).map (α_ X Y Z).hom =
      (α_ ((lift fo fc h).obj X) ((lift fo fc h).obj Y) ((lift fo fc h).obj Z)).hom :=
  (congrArg (lift fo fc h).map (CategoryTheory.Quotient.associator_hom_obj _ _ _)).trans
    (FreeMonoidal.lift_map_associator_hom fo fc X.as Y.as Z.as)

/-- `lift fo fc h` sends the inverse associator to the inverse associator. -/
@[simp]
theorem lift_map_associator_inv (X Y Z : S.Presented R) :
    (lift fo fc h).map (α_ X Y Z).inv =
      (α_ ((lift fo fc h).obj X) ((lift fo fc h).obj Y) ((lift fo fc h).obj Z)).inv :=
  (congrArg (lift fo fc h).map (CategoryTheory.Quotient.associator_inv_obj _ _ _)).trans
    (FreeMonoidal.lift_map_associator_inv fo fc X.as Y.as Z.as)

/- The unitor lemmas are not `@[simp]`, matching `FreeMonoidal.lift`. -/

/-- `lift fo fc h` sends the forward left unitor to the forward left unitor. -/
theorem lift_map_leftUnitor_hom (X : S.Presented R) :
    (lift fo fc h).map (λ_ X).hom = (λ_ ((lift fo fc h).obj X)).hom :=
  (congrArg (lift fo fc h).map (CategoryTheory.Quotient.leftUnitor_hom_obj _)).trans
    (FreeMonoidal.lift_map_leftUnitor_hom fo fc X.as)

/-- `lift fo fc h` sends the inverse left unitor to the inverse left unitor. -/
theorem lift_map_leftUnitor_inv (X : S.Presented R) :
    (lift fo fc h).map (λ_ X).inv = (λ_ ((lift fo fc h).obj X)).inv :=
  (congrArg (lift fo fc h).map (CategoryTheory.Quotient.leftUnitor_inv_obj _)).trans
    (FreeMonoidal.lift_map_leftUnitor_inv fo fc X.as)

/-- `lift fo fc h` sends the forward right unitor to the forward right unitor. -/
theorem lift_map_rightUnitor_hom (X : S.Presented R) :
    (lift fo fc h).map (ρ_ X).hom = (ρ_ ((lift fo fc h).obj X)).hom :=
  (congrArg (lift fo fc h).map (CategoryTheory.Quotient.rightUnitor_hom_obj _)).trans
    (FreeMonoidal.lift_map_rightUnitor_hom fo fc X.as)

/-- `lift fo fc h` sends the inverse right unitor to the inverse right unitor. -/
theorem lift_map_rightUnitor_inv (X : S.Presented R) :
    (lift fo fc h).map (ρ_ X).inv = (ρ_ ((lift fo fc h).obj X)).inv :=
  (congrArg (lift fo fc h).map (CategoryTheory.Quotient.rightUnitor_inv_obj _)).trans
    (FreeMonoidal.lift_map_rightUnitor_inv fo fc X.as)

end Lift

/-- An interpretation `(fo, fc)` of `S` in a monoidal category `D` factors through
`quotientFunctor R` as a strong monoidal functor, up to monoidal natural isomorphism, if and only
if `FreeMonoidal.lift fo fc` identifies every pair of morphisms related by `R`. -/
theorem exists_monoidal_quotientFunctor_comp_iso_lift_iff (R : HomRel S.FreeMonoidal)
    {D : Type u'} [Category.{v'} D] [MonoidalCategory D] (fo : S.Obj → D)
    (fc : ∀ g : S.Coupon,
      FreeMonoidalCategory.projectObj fo (S.src g) ⟶ FreeMonoidalCategory.projectObj fo (S.tgt g)) :
    (∃ (G : S.Presented R ⥤ D) (_ : G.Monoidal)
      (e : quotientFunctor R ⋙ G ≅ FreeMonoidal.lift fo fc), NatTrans.IsMonoidal e.hom) ↔
      ∀ ⦃X Y : S.FreeMonoidal⦄ ⦃f g : X ⟶ Y⦄, R f g →
        (FreeMonoidal.lift fo fc).map f = (FreeMonoidal.lift fo fc).map g :=
  (CategoryTheory.Quotient.exists_monoidal_functor_comp_iso_iff _ _).trans
    ⟨fun h _ _ _ _ hfg ↦ h (.of hfg), fun h _ _ _ _ hfg ↦ HomRel.MonoidalClosure.map_eq h hfg⟩

section Uniqueness

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

open Functor.LaxMonoidal in
/-- A monoidal natural transformation between lax monoidal functors out of `S.Presented R` is
determined on generating objects if the unit comparison of `F` and its tensorators with a
generating object on the right are epimorphisms. -/
theorem natTrans_ext {F G : S.Presented R ⥤ D} [F.LaxMonoidal] [hε : Epi (ε F)]
    [hμ : ∀ X a, Epi (μ F X ((quotientFunctor R).obj (.of a)))] [G.LaxMonoidal] {α β : F ⟶ G}
    [NatTrans.IsMonoidal α] [NatTrans.IsMonoidal β]
    (h : ∀ a, α.app ((quotientFunctor R).obj (.of a)) = β.app ((quotientFunctor R).obj (.of a))) :
    α = β :=
  CategoryTheory.Quotient.natTrans_ext _ _
    (FreeMonoidal.natTrans_ext (hε := by rw [comp_ε]; infer_instance)
      (hμ := fun _ _ ↦ by rw [comp_μ]; infer_instance) h)

variable (F G : S.Presented R ⥤ D) [F.Monoidal] [G.Monoidal]
  (e : ∀ a, F.obj ((quotientFunctor R).obj (.of a)) ≅ G.obj ((quotientFunctor R).obj (.of a)))

/-- Two strong monoidal functors out of the monoidal category presented by `S` and `R` that agree
up to isomorphisms `e` on the generating objects, compatibly with every coupon, are isomorphic by
a monoidal natural isomorphism extending `e`. The compatibility is stated with the isomorphisms
`FreeMonoidal.wordIso` which `e` induces on all tensor words. -/
def monoidalNatIso
    (he : ∀ g, F.map ((quotientFunctor R).map (FreeMonoidal.coupon g)) ≫
        (FreeMonoidal.wordIso (quotientFunctor R ⋙ F) (quotientFunctor R ⋙ G) e (S.tgt g)).hom =
      (FreeMonoidal.wordIso (quotientFunctor R ⋙ F) (quotientFunctor R ⋙ G) e (S.src g)).hom ≫
        G.map ((quotientFunctor R).map (FreeMonoidal.coupon g))) :
    F ≅ G :=
  CategoryTheory.Quotient.natIsoLift _ (FreeMonoidal.monoidalNatIso he)

variable {F G e}
  (he : ∀ g, F.map ((quotientFunctor R).map (FreeMonoidal.coupon g)) ≫
      (FreeMonoidal.wordIso (quotientFunctor R ⋙ F) (quotientFunctor R ⋙ G) e (S.tgt g)).hom =
    (FreeMonoidal.wordIso (quotientFunctor R ⋙ F) (quotientFunctor R ⋙ G) e (S.src g)).hom ≫
      G.map ((quotientFunctor R).map (FreeMonoidal.coupon g)))

@[simp]
theorem monoidalNatIso_hom_app (X : S.FreeMonoidal) :
    (monoidalNatIso F G e he).hom.app ((quotientFunctor R).obj X) =
      (FreeMonoidal.wordIso (quotientFunctor R ⋙ F) (quotientFunctor R ⋙ G) e X.as).hom :=
  FreeMonoidal.monoidalNatIso_hom_app he X

theorem monoidalNatIso_hom_app_of (a : S.Obj) :
    (monoidalNatIso F G e he).hom.app ((quotientFunctor R).obj (.of a)) = (e a).hom :=
  FreeMonoidal.monoidalNatIso_hom_app_of he a

instance : NatTrans.IsMonoidal (monoidalNatIso F G e he).hom :=
  inferInstanceAs (NatTrans.IsMonoidal
    (CategoryTheory.Quotient.natTransLift _ (FreeMonoidal.monoidalNatIso he).hom))

end Uniqueness

section Substitution

variable {T : TensorSignature.{u', v'}} {R' : HomRel T.FreeMonoidal} (σ : Substitution S T)
  (h : ∀ ⦃X Y : S.FreeMonoidal⦄ ⦃f g : X ⟶ Y⦄, R f g →
    (quotientFunctor R').map (σ.toFunctor.map f) = (quotientFunctor R').map (σ.toFunctor.map g))

/-- The functor between presented monoidal categories induced by a substitution
`σ : Substitution S T` which sends the two sides of every equation of `R` to morphisms identified
in `T.Presented R'`. It is strict monoidal, with identity tensorator and unit comparison. -/
-- The body is exposed so that the object part reduces, as for `lift`: the statements of
-- `mapSubst_ε` and its companions only typecheck once objects of the form `(mapSubst σ h).obj X`
-- reduce to the corresponding tensor products in `T.Presented R'`.
@[expose] def mapSubst : S.Presented R ⥤ T.Presented R' :=
  CategoryTheory.Quotient.lift _ (σ.toFunctor ⋙ quotientFunctor R') fun _ _ _ _ hfg ↦
    HomRel.MonoidalClosure.map_eq (F := σ.toFunctor ⋙ quotientFunctor R') h hfg

instance : (mapSubst σ h).Monoidal :=
  CategoryTheory.Quotient.liftMonoidal _ _

/-- The functor `mapSubst σ h` restricts along the quotient functors to the functor
`σ.toFunctor` between the free monoidal categories. -/
theorem quotientFunctor_comp_mapSubst :
    quotientFunctor R ⋙ mapSubst σ h = σ.toFunctor ⋙ quotientFunctor R' :=
  CategoryTheory.Quotient.lift_spec _ _ _

@[simp]
theorem mapSubst_obj (X : S.FreeMonoidal) :
    (mapSubst σ h).obj ((quotientFunctor R).obj X) =
      (quotientFunctor R').obj (σ.toFunctor.obj X) :=
  (rfl)

/-- `mapSubst σ h` preserves tensor products of objects strictly. -/
@[simp]
theorem mapSubst_obj_tensor (X Y : S.Presented R) :
    (mapSubst σ h).obj (X ⊗ Y) = (mapSubst σ h).obj X ⊗ (mapSubst σ h).obj Y := rfl

/-- `mapSubst σ h` preserves the tensor unit strictly. -/
@[simp]
theorem mapSubst_obj_tensorUnit :
    (mapSubst σ h).obj (𝟙_ (S.Presented R)) = 𝟙_ (T.Presented R') := rfl

@[simp]
theorem mapSubst_map {X Y : S.FreeMonoidal} (f : X ⟶ Y) :
    (mapSubst σ h).map ((quotientFunctor R).map f) =
      (quotientFunctor R').map (σ.toFunctor.map f) :=
  (rfl)

/- The free-level computation rules are those of `FreeMonoidal.lift`, of which `σ.toFunctor` is
an instance. -/

/-- `mapSubst σ h` preserves left whiskering strictly. -/
@[simp]
theorem mapSubst_map_whiskerLeft (X : S.Presented R) {Y₁ Y₂ : S.Presented R} (f : Y₁ ⟶ Y₂) :
    (mapSubst σ h).map (X ◁ f) = (mapSubst σ h).obj X ◁ (mapSubst σ h).map f := by
  obtain ⟨f, rfl⟩ := (quotientFunctor R).map_surjective f
  exact (congrArg (quotientFunctor R').map (FreeMonoidal.lift_map_whiskerLeft _ _ X.as f)).trans
    (CategoryTheory.Quotient.whiskerLeft_map _ _).symm

/-- `mapSubst σ h` preserves right whiskering strictly. -/
@[simp]
theorem mapSubst_map_whiskerRight {X₁ X₂ : S.Presented R} (f : X₁ ⟶ X₂) (Y : S.Presented R) :
    (mapSubst σ h).map (f ▷ Y) = (mapSubst σ h).map f ▷ (mapSubst σ h).obj Y := by
  obtain ⟨f, rfl⟩ := (quotientFunctor R).map_surjective f
  exact (congrArg (quotientFunctor R').map (FreeMonoidal.lift_map_whiskerRight _ _ f Y.as)).trans
    (CategoryTheory.Quotient.map_whiskerRight _ _).symm

/-- `mapSubst σ h` preserves tensor products of morphisms strictly. -/
@[simp]
theorem mapSubst_map_tensorHom {X₁ Y₁ X₂ Y₂ : S.Presented R} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (mapSubst σ h).map (f ⊗ₘ g) = (mapSubst σ h).map f ⊗ₘ (mapSubst σ h).map g := by
  obtain ⟨f, rfl⟩ := (quotientFunctor R).map_surjective f
  obtain ⟨g, rfl⟩ := (quotientFunctor R).map_surjective g
  exact (congrArg (mapSubst σ h).map (CategoryTheory.Quotient.map_tensorHom_map f g)).trans
    ((congrArg (quotientFunctor R').map (FreeMonoidal.lift_map_tensorHom _ _ f g)).trans
      (CategoryTheory.Quotient.map_tensorHom_map _ _).symm)

/-- `mapSubst σ h` sends the forward associator to the forward associator of `T.Presented R'`. -/
@[simp]
theorem mapSubst_map_associator_hom (X Y Z : S.Presented R) :
    (mapSubst σ h).map (α_ X Y Z).hom =
      (α_ ((mapSubst σ h).obj X) ((mapSubst σ h).obj Y) ((mapSubst σ h).obj Z)).hom :=
  (congrArg (quotientFunctor R').map
    (FreeMonoidal.lift_map_associator_hom _ _ X.as Y.as Z.as)).trans
    (CategoryTheory.Quotient.associator_hom_obj _ _ _).symm

/-- `mapSubst σ h` sends the inverse associator to the inverse associator of `T.Presented R'`. -/
@[simp]
theorem mapSubst_map_associator_inv (X Y Z : S.Presented R) :
    (mapSubst σ h).map (α_ X Y Z).inv =
      (α_ ((mapSubst σ h).obj X) ((mapSubst σ h).obj Y) ((mapSubst σ h).obj Z)).inv :=
  (congrArg (quotientFunctor R').map
    (FreeMonoidal.lift_map_associator_inv _ _ X.as Y.as Z.as)).trans
    (CategoryTheory.Quotient.associator_inv_obj _ _ _).symm

/- The unitor lemmas are not `@[simp]`, matching `FreeMonoidal.lift`. -/

/-- `mapSubst σ h` sends the forward left unitor to the forward left unitor of
`T.Presented R'`. -/
theorem mapSubst_map_leftUnitor_hom (X : S.Presented R) :
    (mapSubst σ h).map (λ_ X).hom = (λ_ ((mapSubst σ h).obj X)).hom :=
  (congrArg (quotientFunctor R').map (FreeMonoidal.lift_map_leftUnitor_hom _ _ X.as)).trans
    (CategoryTheory.Quotient.leftUnitor_hom_obj _).symm

/-- `mapSubst σ h` sends the inverse left unitor to the inverse left unitor of
`T.Presented R'`. -/
theorem mapSubst_map_leftUnitor_inv (X : S.Presented R) :
    (mapSubst σ h).map (λ_ X).inv = (λ_ ((mapSubst σ h).obj X)).inv :=
  (congrArg (quotientFunctor R').map (FreeMonoidal.lift_map_leftUnitor_inv _ _ X.as)).trans
    (CategoryTheory.Quotient.leftUnitor_inv_obj _).symm

/-- `mapSubst σ h` sends the forward right unitor to the forward right unitor of
`T.Presented R'`. -/
theorem mapSubst_map_rightUnitor_hom (X : S.Presented R) :
    (mapSubst σ h).map (ρ_ X).hom = (ρ_ ((mapSubst σ h).obj X)).hom :=
  (congrArg (quotientFunctor R').map (FreeMonoidal.lift_map_rightUnitor_hom _ _ X.as)).trans
    (CategoryTheory.Quotient.rightUnitor_hom_obj _).symm

/-- `mapSubst σ h` sends the inverse right unitor to the inverse right unitor of
`T.Presented R'`. -/
theorem mapSubst_map_rightUnitor_inv (X : S.Presented R) :
    (mapSubst σ h).map (ρ_ X).inv = (ρ_ ((mapSubst σ h).obj X)).inv :=
  (congrArg (quotientFunctor R').map (FreeMonoidal.lift_map_rightUnitor_inv _ _ X.as)).trans
    (CategoryTheory.Quotient.rightUnitor_inv_obj _).symm

@[simp]
theorem mapSubst_ε : Functor.LaxMonoidal.ε (mapSubst σ h) = 𝟙 _ :=
  (CategoryTheory.Quotient.lift_ε _ _).trans <| by
    simp only [Functor.LaxMonoidal.comp_ε, CategoryTheory.Quotient.functor_ε,
      Substitution.toFunctor_ε, Category.id_comp]
    exact (quotientFunctor R').map_id _

@[simp]
theorem mapSubst_η : Functor.OplaxMonoidal.η (mapSubst σ h) = 𝟙 _ :=
  (CategoryTheory.Quotient.lift_η _ _).trans <| by
    simp only [Functor.OplaxMonoidal.comp_η, CategoryTheory.Quotient.functor_η,
      Substitution.toFunctor_η, Category.comp_id]
    exact (quotientFunctor R').map_id _

@[simp]
theorem mapSubst_μ (X Y : S.Presented R) : Functor.LaxMonoidal.μ (mapSubst σ h) X Y = 𝟙 _ :=
  (CategoryTheory.Quotient.lift_μ _ _ X.as Y.as).trans <| by
    simp only [Functor.LaxMonoidal.comp_μ, CategoryTheory.Quotient.functor_μ,
      Substitution.toFunctor_μ]
    exact (Category.id_comp _).trans ((quotientFunctor R').map_id _)

@[simp]
theorem mapSubst_δ (X Y : S.Presented R) : Functor.OplaxMonoidal.δ (mapSubst σ h) X Y = 𝟙 _ :=
  (CategoryTheory.Quotient.lift_δ _ _ X.as Y.as).trans <| by
    simp only [Functor.OplaxMonoidal.comp_δ, CategoryTheory.Quotient.functor_δ,
      Substitution.toFunctor_δ, Category.comp_id]
    exact (quotientFunctor R').map_id _

/-- The identity substitution induces the identity functor of `S.Presented R`. -/
@[simp]
theorem mapSubst_id
    (h : ∀ ⦃X Y : S.FreeMonoidal⦄ ⦃f g : X ⟶ Y⦄, R f g →
      (quotientFunctor R).map ((Substitution.id S).toFunctor.map f) =
        (quotientFunctor R).map ((Substitution.id S).toFunctor.map g)) :
    mapSubst (Substitution.id S) h = 𝟭 (S.Presented R) :=
  CategoryTheory.Quotient.lift_unique' _ _ _ <| by
    rw [quotientFunctor_comp_mapSubst, Substitution.toFunctor_id, Functor.id_comp,
      Functor.comp_id]

/-- A composite substitution induces the composite of the induced functors between presented
monoidal categories. -/
theorem mapSubst_comp {U : TensorSignature.{u'', v''}} {R'' : HomRel U.FreeMonoidal}
    (τ : Substitution T U)
    (h' : ∀ ⦃X Y : T.FreeMonoidal⦄ ⦃f g : X ⟶ Y⦄, R' f g →
      (quotientFunctor R'').map (τ.toFunctor.map f) = (quotientFunctor R'').map (τ.toFunctor.map g))
    (h'' : ∀ ⦃X Y : S.FreeMonoidal⦄ ⦃f g : X ⟶ Y⦄, R f g →
      (quotientFunctor R'').map ((σ.comp τ).toFunctor.map f) =
        (quotientFunctor R'').map ((σ.comp τ).toFunctor.map g)) :
    mapSubst (σ.comp τ) h'' = mapSubst σ h ⋙ mapSubst τ h' :=
  CategoryTheory.Quotient.lift_unique' _ _ _ <| by
    rw [quotientFunctor_comp_mapSubst, Substitution.toFunctor_comp, ← Functor.assoc,
      quotientFunctor_comp_mapSubst, Functor.assoc σ.toFunctor (quotientFunctor R'),
      quotientFunctor_comp_mapSubst, Functor.assoc]

end Substitution

end Presented

end TauCeti.TensorSignature
