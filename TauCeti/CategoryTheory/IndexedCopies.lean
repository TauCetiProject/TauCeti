/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Indexed copies of the objects of a category

For a type `A` of indices and a category `C`, the category `TauCeti.IndexedCopies A C` has a copy
`(a, x)` of each object `x` of `C` for each index `a`, and the arrows of `C` between them. It is the
category induced by the projection `A × C → C`, so all copies of an object are isomorphic.

A diagram `F : I ⥤ C` on a linear order and a linear order on `A` give the diagram
`TauCeti.IndexedCopies.lexDiagram A F` of all copies of the objects of `F`, on the lexicographic
product of `I` and `A`. Subdividing the simplices of a classifying space uses these diagrams.

## Main declarations

* `TauCeti.IndexedCopies A C`: pairs of an index and an object of `C`, with the arrows of `C`.
* `TauCeti.IndexedCopies.inclusion`: the functor sending an object to its copy with a fixed index.
* `TauCeti.IndexedCopies.map`: the functor on indexed copies induced by a functor.
* `TauCeti.IndexedCopies.lexDiagram`: the diagram of copies of the objects of a diagram.
-/

public section

open CategoryTheory

namespace TauCeti

/-- The category whose objects are pairs `(a, x)` of an index `a : A` and an object `x` of `C`, and
whose arrows `(a, x) ⟶ (b, y)` are the arrows `x ⟶ y` of `C`. -/
abbrev IndexedCopies (A : Type*) (C : Type*) : Type _ :=
  InducedCategory C (Prod.snd : A × C → C)

namespace IndexedCopies

/-- The copy of the object `x` with index `a`. -/
abbrev mk {A C : Type*} (a : A) (x : C) : IndexedCopies A C := (a, x)

variable {A I J : Type*} {C D : Type*} [Category C] [Category D]

/-- An arrow `x ⟶ y` of `C`, read as an arrow from the copy of `x` with index `a` to the copy of
`y` with index `b`. -/
abbrev homMk (a b : A) {x y : C} (h : x ⟶ y) : mk a x ⟶ mk b y :=
  InducedCategory.homMk h

/-! The bodies of the following functors are exposed because the types of the lemmas about their
action on arrows only make sense after unfolding their action on objects. -/

/-- The functor `x ↦ (a, x)` sending an object to its copy with index `a`. -/
@[expose, simps]
def inclusion (a : A) : C ⥤ IndexedCopies A C where
  obj x := mk a x
  map h := homMk a a h

/-- The functor `(a, x) ↦ (a, Φ x)` induced by a functor `Φ`. -/
@[expose, simps]
def map (A : Type*) (Φ : C ⥤ D) : IndexedCopies A C ⥤ IndexedCopies A D where
  obj m := (m.1, Φ.obj m.2)
  map h := InducedCategory.homMk (Φ.map h.hom)
  map_id _ := InducedCategory.hom_ext (Φ.map_id _)
  map_comp _ _ := InducedCategory.hom_ext (Φ.map_comp _ _)

/-- Forgetting the index of the copy with index `a` gives back the object. -/
@[simp]
theorem inclusion_comp_inducedFunctor (a : A) :
    (inclusion a : C ⥤ IndexedCopies A C) ⋙ inducedFunctor _ = 𝟭 C := (rfl)

variable [LinearOrder I] [LinearOrder J] [LinearOrder A]

/-- The diagram of copies of the objects of a diagram `F : I ⥤ C` on a linear order: the object at
`(i, a)` is the copy of `F i` with index `a`. The pairs `(i, a)` are ordered lexicographically, and
the arrow from `(i, a)` to `(j, b)` is that of `F` from `i` to `j`. -/
@[expose, simps]
def lexDiagram (A : Type*) [LinearOrder A] (F : I ⥤ C) : Lex (I × A) ⥤ IndexedCopies A C where
  obj p := ((ofLex p).2, F.obj (ofLex p).1)
  map h := InducedCategory.homMk (F.map (homOfLE (Prod.Lex.monotone_fst _ _ (leOfHom h))))
  map_id _ := InducedCategory.hom_ext (F.map_id _)
  map_comp _ _ := InducedCategory.hom_ext (F.map_comp _ _)

/-- The copies of the objects of `F ⋙ Φ` are the images under `Φ` of the copies of those of `F`. -/
theorem lexDiagram_comp (F : I ⥤ C) (Φ : C ⥤ D) :
    lexDiagram A (F ⋙ Φ) = lexDiagram A F ⋙ map A Φ := (rfl)

/-- Reindexing the diagram of copies along `(i, a) ↦ (f i, a)` is reindexing the original diagram
along `f`. -/
theorem functor_comp_lexDiagram {f : I → J} (hf : Monotone f)
    (hg : Monotone fun p : Lex (I × A) ↦ toLex (f (ofLex p).1, (ofLex p).2)) (F : J ⥤ C) :
    hg.functor ⋙ lexDiagram A F = lexDiagram A (hf.functor ⋙ F) := (rfl)

/-- Restricting the diagram of copies to the pairs `(i, a)` with a fixed index `a` gives the copies
with index `a`. -/
theorem functor_comp_lexDiagram_eq_comp_inclusion {a : A}
    (ha : Monotone fun i : I ↦ toLex (i, a)) (F : I ⥤ C) :
    ha.functor ⋙ lexDiagram A F = F ⋙ inclusion a := (rfl)

end IndexedCopies

end TauCeti
