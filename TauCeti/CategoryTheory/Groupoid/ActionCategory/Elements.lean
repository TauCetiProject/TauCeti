/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action
public import TauCeti.CategoryTheory.Elements
public import TauCeti.CategoryTheory.SingleObj

/-!
# Action categories inside categories of elements

Let `F : C ⥤ Type w` be a functor and `c` an object of `C`. The endomorphisms of `c` act on
`F.obj c`. This file identifies the action category of this action with the full subcategory of
`F.Elements` on the elements over objects isomorphic to `c`. The objects over which the elements
lie are only isomorphic to `c`, not equal to it, and the action category keeps all arrows between
elements, not only the set of orbits.

When `C` is a product of two groupoids, `c = (X, Y)` and `F.obj (X, Y)` is a set of allowed arrows
from `X` to `Y`, this describes the modifications between an object isomorphic to `X` and an object
isomorphic to `Y` as the quotient groupoid of `F.obj (X, Y)` by `Aut X × Aut Y`. For this use,
the acting monoid `M` is arbitrary, with a homomorphism `φ : M →* End c`.

The action category of `M` on `F.obj c` is the category of elements of a functor on `SingleObj M`,
and `φ` is a functor `SingleObj M ⥤ C`. So the results are the case `SingleObj.functor φ` of the
functor `CategoryTheory.Functor.Elements.mapElementsAlong` over an arbitrary base functor.

## Main definitions

* `CategoryTheory.Functor.actionAsFunctorIso`: an action given by `φ : M →* End c` is, as a functor
  on `SingleObj M`, the restriction of `F` along `SingleObj.functor φ`.
* `CategoryTheory.Functor.actionCategoryToElements`: the functor from the action category of `M` on
  `F.obj c` to `F.Elements`, for an action given by `φ : M →* End c`.
* `CategoryTheory.Functor.elementsOverIso`: the elements of `F` over objects isomorphic to `c`.
* `CategoryTheory.Functor.actionCategoryEquivalenceElementsOverIso`: if `φ` is bijective, this
  functor is an equivalence onto the elements over objects isomorphic to `c`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §IX.3.
-/

public section

universe w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] (F : C ⥤ Type w) {c : C} {M : Type*} [Monoid M]
  [MulAction M (F.obj c)] (φ : M →* End c)
  (hφ : ∀ (m : M) (x : F.obj c), F.map (φ m).asHom x = m • x)

/-- If `m : M` acts on `F.obj c` through the endomorphism `φ m` of `c`, then the action of `M` on
`F.obj c`, as a functor on `SingleObj M`, is the restriction of `F` along `SingleObj.functor φ`. -/
def actionAsFunctorIso : actionAsFunctor M (F.obj c) ≅ SingleObj.functor φ ⋙ F :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun m ↦ by
    ext x
    exact (hφ m x).symm

/-- The isomorphism `actionAsFunctorIso` is the identity of `F.obj c`. -/
@[simp]
theorem actionAsFunctorIso_hom_app (a : SingleObj M) :
    (F.actionAsFunctorIso φ hφ).hom.app a = 𝟙 (F.obj c) :=
  (rfl)

/-- The inverse of the isomorphism `actionAsFunctorIso` is the identity of `F.obj c`. -/
@[simp]
theorem actionAsFunctorIso_inv_app (a : SingleObj M) :
    (F.actionAsFunctorIso φ hφ).inv.app a = 𝟙 (F.obj c) :=
  (rfl)

/-- The functor from the action category of `M` on `F.obj c` to the category of elements of `F`,
when `m : M` acts through the endomorphism `φ m` of `c`. It sends the point `x` to the element `x`
over `c`, and the arrow labelled `m` to the arrow given by `φ m`. -/
-- The body is exposed because the type of `actionCategoryToElements_map_hom` contains the values on
-- objects.
@[expose]
def actionCategoryToElements : ActionCategory M (F.obj c) ⥤ F.Elements :=
  Elements.mapElementsAlong (SingleObj.functor φ) (F.actionAsFunctorIso φ hφ).hom

/-- The point `x` goes to the element `x` over `c`. -/
@[simp]
theorem actionCategoryToElements_obj (a : ActionCategory M (F.obj c)) :
    (F.actionCategoryToElements φ hφ).obj a = F.elementsMk c a.back :=
  (rfl)

/-- The arrow labelled `m` goes to the arrow given by `φ m`. -/
@[simp]
theorem actionCategoryToElements_map_hom {a b : ActionCategory M (F.obj c)} (g : a ⟶ b) :
    ((F.actionCategoryToElements φ hφ).map g).hom = (φ g.hom).asHom :=
  (rfl)

/-- The functor to the category of elements is faithful if `φ` is injective. -/
theorem faithful_actionCategoryToElements (h : Function.Injective φ) :
    (F.actionCategoryToElements φ hφ).Faithful :=
  have := (SingleObj.faithful_functor_iff φ).2 h
  Elements.faithful_mapElementsAlong _ _

/-- The functor to the category of elements is full if `φ` is surjective. -/
theorem full_actionCategoryToElements (h : Function.Surjective φ) :
    (F.actionCategoryToElements φ hφ).Full :=
  have := (SingleObj.full_functor_iff φ).2 h
  Elements.full_mapElementsAlong _ _

/-- The elements of `F` over the objects isomorphic to `c`. -/
def elementsOverIso (c : C) : ObjectProperty F.Elements :=
  (ObjectProperty.singleton c).isoClosure.inverseImage (Elements.π F)

@[simp]
theorem elementsOverIso_iff {e : F.Elements} : F.elementsOverIso c e ↔ Nonempty (e.obj ≅ c) := by
  simp [elementsOverIso, ObjectProperty.prop_isoClosure_iff]

instance (c : C) : (F.elementsOverIso c).IsClosedUnderIsomorphisms :=
  inferInstanceAs
    ((ObjectProperty.singleton c).isoClosure.inverseImage (Elements.π F)).IsClosedUnderIsomorphisms

/-- **The elements over objects isomorphic to `c` form an action category.** If `M` acts on
`F.obj c` through a bijective homomorphism `φ : M →* End c`, then the action category of `M` on
`F.obj c` is equivalent to the full subcategory of `F.Elements` on the elements over objects
isomorphic to `c`. -/
noncomputable def actionCategoryEquivalenceElementsOverIso (h : Function.Bijective φ) :
    ActionCategory M (F.obj c) ≌ (F.elementsOverIso c).FullSubcategory :=
  have := (SingleObj.faithful_functor_iff φ).2 h.injective
  have := (SingleObj.full_functor_iff φ).2 h.surjective
  (Elements.mapElementsAlongEquivalence (SingleObj.functor φ) (F.actionAsFunctorIso φ hφ).hom).trans
    (ObjectProperty.fullSubcategoryCongr
      (congrArg (·.inverseImage (Elements.π F)) (SingleObj.essImage_functor φ)))

/-- The functor of `actionCategoryEquivalenceElementsOverIso` is `actionCategoryToElements`, with
values in the elements over objects isomorphic to `c`. -/
@[simp]
theorem actionCategoryEquivalenceElementsOverIso_functor (h : Function.Bijective φ) :
    (F.actionCategoryEquivalenceElementsOverIso φ hφ h).functor =
      (F.elementsOverIso c).lift (F.actionCategoryToElements φ hφ)
        (fun _ ↦ F.elementsOverIso_iff.2 ⟨Iso.refl c⟩) := by
  simp only [actionCategoryEquivalenceElementsOverIso, Equivalence.trans_functor,
    Elements.mapElementsAlongEquivalence_functor]
  rfl

/-- The equivalence with the elements over objects isomorphic to `c`, followed by the inclusion into
all elements, is the functor `actionCategoryToElements`. -/
theorem actionCategoryEquivalenceElementsOverIso_functor_comp_ι (h : Function.Bijective φ) :
    (F.actionCategoryEquivalenceElementsOverIso φ hφ h).functor ⋙ (F.elementsOverIso c).ι =
      F.actionCategoryToElements φ hφ := by
  rw [actionCategoryEquivalenceElementsOverIso_functor]
  rfl

end CategoryTheory.Functor
