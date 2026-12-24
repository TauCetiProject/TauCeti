/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Quotient
public import Mathlib.Order.CompleteLattice.Basic

/-!
# Joins and images of relations on morphisms

Mathlib's `HomRel C` is the type of relations between parallel morphisms of a category `C`,
used to form quotient categories. This file orders these relations by inclusion, so that two
families of equations `r` and `s` can be imposed together as their join `r ⊔ s`, and it
transports a relation along a functor: `HomRel.map F s` relates the images `F.map f` and
`F.map g` of every pair of morphisms related by `s`. Along a quotient functor, the image is the
relation that a second family of equations induces on the first quotient.

## Main definitions and results

* the instance `CompleteLattice (HomRel C)`: the pointwise order, characterized by
  `HomRel.le_iff` and `HomRel.sup_iff`;
* `HomRel.map F s`: the image of `s` along the functor `F`, with its universal property
  `HomRel.map_le_iff`.
-/

public section

universe v v' u u'

open CategoryTheory

namespace HomRel

variable {C : Type u} [Category.{v} C]

/-- Relations between parallel morphisms are ordered by inclusion: `r ≤ s` when every pair of
morphisms related by `r` is related by `s`. -/
instance instCompleteLattice : CompleteLattice (HomRel C) :=
  inferInstanceAs (CompleteLattice (∀ ⦃X Y : C⦄, (X ⟶ Y) → (X ⟶ Y) → Prop))

/-- One relation is below another when every pair related by the first is related by the
second. -/
theorem le_iff {r s : HomRel C} :
    r ≤ s ↔ ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, r f g → s f g :=
  Iff.rfl

/-- The join of two relations relates the pairs related by either of them. -/
@[simp]
theorem sup_iff {r s : HomRel C} {X Y : C} {f g : X ⟶ Y} : (r ⊔ s) f g ↔ r f g ∨ s f g :=
  Iff.rfl

variable {D : Type u'} [Category.{v'} D]

/-- The image of a relation `s` on the morphisms of `C` along a functor `F : C ⥤ D`: it relates
`F.map f` and `F.map g` whenever `s` relates `f` and `g`. -/
inductive map (F : C ⥤ D) (s : HomRel C) : HomRel D
  | mk {X Y : C} {f g : X ⟶ Y} : s f g → map F s (F.map f) (F.map g)

/-- The image of `s` along `F` is contained in a relation `t` exactly when `t` relates the
images of all pairs related by `s`. -/
theorem map_le_iff {F : C ⥤ D} {s : HomRel C} {t : HomRel D} :
    s.map F ≤ t ↔ ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, s f g → t (F.map f) (F.map g) :=
  ⟨fun h _ _ _ _ hfg ↦ le_iff.1 h (map.mk hfg), fun h ↦ le_iff.2 fun _ _ _ _ hfg ↦ by
    cases hfg with | mk hfg => exact h hfg⟩

end HomRel
