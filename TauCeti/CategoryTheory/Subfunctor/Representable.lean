/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.CategoryTheory.Yoneda

import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Representations of subfunctors

This file records the compatibility of a representing equivalence with the underlying functor
when the represented presheaf is a subfunctor.

It also gives a criterion for the inclusion of a subfunctor `U` of a functor `Y : C ⥤ Type` to be
relatively representable with respect to `uliftCoyoneda`, that is, for its pull-back along every
point `Hom(A, -) ⟶ Y` to be corepresentable over `Hom(A, -)`
(`CategoryTheory.Subfunctor.relativelyRepresentable_ι_of_forall_exists_epi`): it suffices that for
every point `y ∈ Y(A)` there is an epimorphism `φ : A ⟶ B` through which exactly the morphisms
along which `y` lands in `U` factor. For functors on commutative rings, such inclusions are the
affine ones; examples are the loci where given elements vanish (with `φ` a quotient map) or become
units (with `φ` a localization).
-/

public section

open CategoryTheory Limits Opposite

universe u v w

namespace CategoryTheory.Subfunctor

/-- Mapping in a subfunctor sends an element to the image of its underlying value. -/
@[simp]
theorem toFunctor_map_val {C : Type u} [Category.{v} C] {F : C ⥤ Type w}
    (G : Subfunctor F) {X Y : C} (f : X ⟶ Y) (x : G.toFunctor.obj X) :
    (G.toFunctor.map f x).val = F.map f x.val := rfl

/-- The inclusion of a subfunctor `U` of `Y : C ⥤ Type` is relatively representable with respect to
`uliftCoyoneda` as soon as, for every point `y ∈ Y(A)`, there is an epimorphism `φ : A ⟶ B` such
that `y` lands in `U` along a morphism `g : A ⟶ D` exactly when `g` factors through `φ`: the
pull-back of `U` along the point `Hom(A, -) ⟶ Y` given by `y` is then `Hom(B, -)`. -/
theorem relativelyRepresentable_ι_of_forall_exists_epi {C : Type u} [Category.{v} C]
    {Y : C ⥤ Type (max w v)} (U : Subfunctor Y)
    (h : ∀ (A : C) (y : Y.obj A), ∃ (B : C) (φ : A ⟶ B), Epi φ ∧
      ∀ ⦃D : C⦄ (g : A ⟶ D), Y.map g y ∈ U.obj D ↔ ∃ g' : B ⟶ D, φ ≫ g' = g) :
    (uliftCoyoneda.{w} : Cᵒᵖ ⥤ C ⥤ Type (max w v)).relativelyRepresentable U.ι := by
  intro a p
  obtain ⟨y, rfl⟩ := uliftCoyonedaEquiv.{w}.symm.surjective p
  obtain ⟨B, φ, hφ, hU⟩ := h a.unop y
  -- The point `Hom(B, -) ⟶ Y` given by the image of `y` in `Y(B)` lands in `U`.
  have hrange : Subfunctor.range (uliftCoyoneda.{w}.map φ.op ≫ uliftCoyonedaEquiv.symm y) ≤ U := by
    rintro D _ ⟨⟨k⟩, rfl⟩
    simpa using (hU (φ ≫ k)).2 ⟨k, rfl⟩
  refine ⟨op B, φ.op, Subfunctor.lift _ hrange,
    IsPullback.of_forall_isPullback_app fun D ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩⟩
  · exact congrArg (fun f ↦ f.app D) (Subfunctor.lift_ι _ hrange)
  · rintro ⟨k₁⟩ ⟨k₂⟩ ⟨-, hk⟩
    exact ULift.ext ((cancel_epi φ).1 (congrArg ULift.down hk))
  · rintro ⟨x, hx⟩ ⟨k⟩ hxk
    have hxk : Y.map k y = x := by simpa using hxk.symm
    obtain ⟨k', rfl⟩ := (hU k).1 (hxk ▸ hx)
    exact ⟨⟨k'⟩, Subtype.ext (by simpa using hxk), rfl⟩

end CategoryTheory.Subfunctor

namespace CategoryTheory.Functor.RepresentableBy

variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w} {G : Subfunctor F} {Y : C}

/-- The element classified by a composite in a represented subfunctor is the corresponding
restriction of the underlying element. -/
theorem homEquiv_comp_val (e : G.toFunctor.RepresentableBy Y) {X X' : C}
    (f : X ⟶ X') (g : X' ⟶ Y) :
    (e.homEquiv (f ≫ g)).val = F.map f.op (e.homEquiv g).val := by
  simpa only [Subfunctor.toFunctor_map_val] using congrArg Subtype.val (e.homEquiv_comp f g)

end CategoryTheory.Functor.RepresentableBy
