/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Factorization

/-!
# Factorizations in product categories

If every morphism of `C` factors as a morphism in `L` followed by one in `R`, and every morphism of
`D` factors as a morphism in `L'` followed by one in `R'`, then every morphism of `C × D` factors
as a morphism in `L.prod L'` followed by one in `R.prod R'`. We also show the corresponding
statement for the product of a family of categories.
-/

public section

universe w v v' u u'

namespace CategoryTheory.MorphismProperty

/-- If morphisms of `C` factor through `L` and `R`, and morphisms of `D` through `L'` and `R'`, then
morphisms of `C × D` factor through `L.prod L'` and `R.prod R'`. -/
instance HasFactorization.prod {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (L R : MorphismProperty C) (L' R' : MorphismProperty D) [HasFactorization L R]
    [HasFactorization L' R'] : HasFactorization (L.prod L') (R.prod R') where
  nonempty_mapFactorizationData f :=
    let h := factorizationData L R f.1
    let h' := factorizationData L' R' f.2
    ⟨{ Z := (h.Z, h'.Z), i := (h.i, h'.i), p := (h.p, h'.p)
       hi := ⟨h.hi, h'.hi⟩, hp := ⟨h.hp, h'.hp⟩ }⟩

/-- If morphisms of `C j` factor through `L j` and `R j` for every `j`, then morphisms of the product
of the categories `C j` factor through the classes defined componentwise by `L` and `R`. -/
instance HasFactorization.pi {J : Type w} {C : J → Type u} [∀ j, Category.{v} (C j)]
    (L R : ∀ j, MorphismProperty (C j)) [∀ j, HasFactorization (L j) (R j)] :
    HasFactorization (MorphismProperty.pi L) (MorphismProperty.pi R) where
  nonempty_mapFactorizationData f :=
    let h j := factorizationData (L j) (R j) (f j)
    ⟨{ Z j := (h j).Z, i j := (h j).i, p j := (h j).p
       fac := by ext j; exact (h j).fac
       hi j := (h j).hi, hp j := (h j).hp }⟩

end CategoryTheory.MorphismProperty
