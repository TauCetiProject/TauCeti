/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Iso
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Loose composition on globular hom-categories

Loose composition in a pseudo double category is a functor on the product of its
globular hom-categories. `TauCeti.LooseHom.hcompFunctor` sends a pair of loose arrows
to their loose composite and a pair of globular cells to their horizontal pasting.
It therefore lets constructions on hom-categories use loose composition as an
ordinary bifunctor, including its action on isomorphisms.

The construction reuses Mathlib's `CategoryTheory.Bicategory.precomposing` and
`CategoryTheory.Functor.uncurry`; the map formula identifies their composite
whiskerings with the original double-category cell operation.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications
  of Categories **20** (2008), no. 18, 650–738, §2.
-/

public section

universe u v w x

namespace TauCeti.LooseHom

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Loose composition as a functor on globular hom-categories, acting on morphisms
by horizontal composition of cells. -/
@[expose]
def hcompFunctor (a b c : D) : LooseHom a b × LooseHom b c ⥤ LooseHom a c :=
  Functor.uncurry.obj (Bicategory.precomposing
    (⟨a⟩ : LooseBicat D) (⟨b⟩ : LooseBicat D) (⟨c⟩ : LooseBicat D))

@[simp]
theorem hcompFunctor_obj {a b c : D} (X : LooseHom a b × LooseHom b c) :
    (hcompFunctor a b c).obj X = X.1 ⊙ X.2 := (rfl)

@[simp]
theorem hcompFunctor_map {a b c : D} {X Y : LooseHom a b × LooseHom b c} (f : X ⟶ Y) :
    (hcompFunctor a b c).map f = hcomp f.1 f.2 := by
  -- Uncurrying precomposing gives whiskerRight followed by whiskerLeft definitionally;
  -- the LooseBicat whiskers and hom-category composition are the Globular operations.
  exact (Globular.hcomp_eq_whiskerRight_comp_whiskerLeft f.1 f.2).symm

/-- The action of loose composition on isomorphisms is horizontal pasting of the
corresponding globular isomorphisms. -/
@[simp]
theorem hcompFunctor_mapIso {a b c : D} {m m' : LooseHom a b} {n n' : LooseHom b c}
    (α : GlobularIso m m') (β : GlobularIso n n') :
    (hcompFunctor a b c).mapIso (α.toIso.prod β.toIso) =
      GlobularIso.toIso (α.hcomp β) := by
  apply Iso.ext
  simp only [Functor.mapIso_hom, Iso.prod_hom, GlobularIso.toIso_hom,
    hcompFunctor_map, CellIso.hcomp_hom]
  -- A LooseHom morphism is definitionally its underlying Globular cell.
  rfl

end TauCeti.LooseHom
