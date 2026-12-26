/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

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

## Main definitions

* `CategoryTheory.Functor.actionCategoryToElements`: the functor from the action category of `M` on
  `F.obj c` to `F.Elements`, for an action given by `φ : M →* End c`.
* `CategoryTheory.Functor.actionCategoryEquivalenceElements`: if `φ` is bijective, this functor is
  an equivalence onto the elements over objects isomorphic to `c`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §IX.3.
-/

public section

universe w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] (F : C ⥤ Type w) {c : C} {M : Type*} [Monoid M]
  [MulAction M (F.obj c)] (φ : M →* End c)
  (hφ : ∀ (m : M) (x : F.obj c), F.map (φ m).asHom x = m • x)

/-- The functor from the action category of `M` on `F.obj c` to the category of elements of `F`,
when `m : M` acts through the endomorphism `φ m` of `c`. It sends the point `x` to the element `x`
over `c`, and the arrow labelled `m` to the arrow given by `φ m`. -/
-- The body is exposed because the type of `actionCategoryToElements_map_hom` contains the values on
-- objects.
@[expose]
def actionCategoryToElements : ActionCategory M (F.obj c) ⥤ F.Elements where
  obj a := F.elementsMk c a.back
  map g := Elements.homMk (φ g.hom).asHom ((hφ _ _).trans g.map_val)
  map_id _ := Elements.hom_ext (congrArg End.asHom (map_one φ))
  map_comp g g' := Elements.hom_ext (congrArg End.asHom (map_mul φ g'.hom g.hom))

/-- The point `x` goes to the element `x` over `c`. -/
@[simp]
theorem actionCategoryToElements_obj (x : F.obj c) :
    (F.actionCategoryToElements φ hφ).obj (ActionCategory.objEquiv M _ x) = F.elementsMk c x :=
  (rfl)

/-- The arrow labelled `m` goes to the arrow given by `φ m`. -/
@[simp]
theorem actionCategoryToElements_map_hom {a b : ActionCategory M (F.obj c)} (g : a ⟶ b) :
    ((F.actionCategoryToElements φ hφ).map g).hom = (φ g.hom).asHom :=
  (rfl)

/-- The functor to the category of elements is faithful if `φ` is injective. -/
theorem faithful_actionCategoryToElements (h : Function.Injective φ) :
    (F.actionCategoryToElements φ hφ).Faithful where
  map_injective {_ _ _ _} hg := Elements.hom_ext (h (congrArg (fun f ↦ End.of f.hom) hg))

/-- The functor to the category of elements is full if `φ` is surjective. -/
theorem full_actionCategoryToElements (h : Function.Surjective φ) :
    (F.actionCategoryToElements φ hφ).Full where
  map_surjective {a b} f := by
    obtain ⟨m, hm⟩ := h (End.of f.hom)
    have hm' : (φ m).asHom = f.hom := congrArg End.asHom hm
    exact ⟨Elements.homMk m ((hφ m a.back).symm.trans (by rw [hm']; exact f.map_val)),
      Elements.hom_ext hm'⟩

/-- The elements of `F` over the objects isomorphic to `c`. -/
def elementsOverIso (c : C) : ObjectProperty F.Elements :=
  fun e ↦ Nonempty (e.obj ≅ c)

@[simp]
theorem elementsOverIso_iff {e : F.Elements} : F.elementsOverIso c e ↔ Nonempty (e.obj ≅ c) :=
  Iff.rfl

/-- **The elements over objects isomorphic to `c` form an action category.** If `M` acts on
`F.obj c` through a bijective homomorphism `φ : M →* End c`, then the action category of `M` on
`F.obj c` is equivalent to the full subcategory of `F.Elements` on the elements over objects
isomorphic to `c`. -/
noncomputable def actionCategoryEquivalenceElements (h : Function.Bijective φ) :
    ActionCategory M (F.obj c) ≌ (F.elementsOverIso c).FullSubcategory :=
  have : ((F.elementsOverIso c).lift (F.actionCategoryToElements φ hφ)
      fun _ ↦ ⟨Iso.refl c⟩).IsEquivalence :=
    { faithful :=
        have := F.faithful_actionCategoryToElements φ hφ h.injective
        ⟨fun hfg ↦ (F.actionCategoryToElements φ hφ).map_injective
          (congrArg (F.elementsOverIso c).ι.map hfg)⟩
      full :=
        have := F.full_actionCategoryToElements φ hφ h.surjective
        ⟨fun f ↦
          let ⟨g, hg⟩ := (F.actionCategoryToElements φ hφ).map_surjective f.hom
          ⟨g, ObjectProperty.hom_ext _ hg⟩⟩
      essSurj := ⟨fun ⟨e, ⟨i⟩⟩ ↦ ⟨ActionCategory.objEquiv M _ (F.map i.hom e.val),
        ⟨ObjectProperty.isoMk _ (Elements.isoMk i.symm (F.map_hom_inv'_apply i e.val))⟩⟩⟩ }
  ((F.elementsOverIso c).lift (F.actionCategoryToElements φ hφ) fun _ ↦ ⟨Iso.refl c⟩).asEquivalence

/-- The equivalence with the elements over objects isomorphic to `c` is the functor
`actionCategoryToElements`. -/
@[simp]
theorem actionCategoryEquivalenceElements_functor_comp_ι (h : Function.Bijective φ) :
    (F.actionCategoryEquivalenceElements φ hφ h).functor ⋙ (F.elementsOverIso c).ι =
      F.actionCategoryToElements φ hφ :=
  (rfl)

end CategoryTheory.Functor
