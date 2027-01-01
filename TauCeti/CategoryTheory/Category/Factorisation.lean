/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Factorisation

/-!
# Factorizations of a morphism and of a natural transformation

Two factorizations of a morphism are equal when their midpoints are equal and their two maps agree
along this equality (`CategoryTheory.Factorisation.ext`).

A factorization of a natural transformation `f` restricts along a functor `F` to a factorization of
`Functor.whiskerLeft F f` (`CategoryTheory.Factorisation.whiskerLeft`). Its factorization equation
is stated at each object (`CategoryTheory.Factorisation.ι_π_app`), and the components of two equal
factorizations of a natural transformation differ by the equality of the midpoints
(`CategoryTheory.Factorisation.congr_ι_app`, `CategoryTheory.Factorisation.congr_π_app`).
-/

public section

namespace CategoryTheory.Factorisation

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- Two factorizations of a morphism with equal midpoints are equal if their first maps and their
second maps are heterogeneously equal. -/
@[ext]
lemma ext {X Y : C} {f : X ⟶ Y} {d d' : Factorisation f} (hmid : d.mid = d'.mid)
    (hι : d.ι ≍ d'.ι) (hπ : d.π ≍ d'.π) : d = d' := by
  cases d
  cases d'
  cases hmid
  cases hι
  cases hπ
  rfl

variable {X Y : D ⥤ E} {f : X ⟶ Y}

/-- The factorization equation of a natural transformation at an object. -/
@[reassoc (attr := simp)]
lemma ι_π_app (d : Factorisation f) (a : D) : d.ι.app a ≫ d.π.app a = f.app a :=
  congr_app d.ι_π a

/-- The components of the first maps of two equal factorizations of a natural transformation. -/
lemma congr_ι_app {d d' : Factorisation f} (h : d = d') (a : D) :
    d.ι.app a = d'.ι.app a ≫ eqToHom (by rw [h]) := by
  cases h
  simp

/-- The components of the second maps of two equal factorizations of a natural transformation. -/
lemma congr_π_app {d d' : Factorisation f} (h : d = d') (a : D) :
    d.π.app a = eqToHom (by rw [h]) ≫ d'.π.app a := by
  cases h
  simp

/-- The factorization of `Functor.whiskerLeft F f` obtained by whiskering the two maps of a
factorization of a natural transformation `f` with a functor `F`. -/
-- The statements of the component lemmas need the midpoint to compute.
@[expose]
def whiskerLeft (F : C ⥤ D) (d : Factorisation f) : Factorisation (Functor.whiskerLeft F f) where
  mid := F ⋙ d.mid
  ι := Functor.whiskerLeft F d.ι
  π := Functor.whiskerLeft F d.π
  ι_π := by rw [← Functor.whiskerLeft_comp, d.ι_π]

/-- The midpoint of a whiskered factorization is the composite functor. -/
@[simp]
lemma whiskerLeft_mid (F : C ⥤ D) (d : Factorisation f) : (whiskerLeft F d).mid = F ⋙ d.mid :=
  (rfl)

/-- The first map of a whiskered factorization at an object. -/
@[simp]
lemma whiskerLeft_ι_app (F : C ⥤ D) (d : Factorisation f) (c : C) :
    (whiskerLeft F d).ι.app c = d.ι.app (F.obj c) := (rfl)

/-- The second map of a whiskered factorization at an object. -/
@[simp]
lemma whiskerLeft_π_app (F : C ⥤ D) (d : Factorisation f) (c : C) :
    (whiskerLeft F d).π.app c = d.π.app (F.obj c) := (rfl)

end CategoryTheory.Factorisation
