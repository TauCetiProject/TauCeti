/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Factorization

/-!
# Factorizations of morphisms

This file has two parts: factorizations in product categories, and the pointed endofunctors of a
functorial factorization.

## Factorizations in product categories

If every morphism of `C` factors as a morphism in `L` followed by one in `R`, and every morphism of
`D` factors as a morphism in `L'` followed by one in `R'`, then every morphism of `C × D` factors
as a morphism in `L.prod L'` followed by one in `R.prod R'`. We also show the corresponding
statement for the product of a family of categories.

## Pointed endofunctors of a functorial factorization

A functorial factorization sends an arrow `f` to `i_f ≫ p_f`. The first and second factors define
endofunctors `lFun` and `rFun` of the arrow category. These have a canonical copoint and point,
respectively. No weak-factorization-system or accessibility hypothesis is needed.

In the literature `lFun`, `rFun`, `copoint` and `point` are usually written `L`, `R`, `ε` and `η`.
When the two classes of the factorization form a weak factorization system, a map lies in the left
class exactly when it admits a coalgebra structure for `(L, ε)`, and in the right class exactly when
it admits an algebra structure for `(R, η)`: such a structure is a chosen lift of the map against
its own factorization.

## References

* R. Garner, M. Kędziorek and E. Riehl, *Lifting accessible model structures*, Journal of Topology
  13 (2020), 59-76, (2.10).
-/

public section

universe w v v' u u'

namespace CategoryTheory.MorphismProperty

/-- If morphisms of `C` factor through `L` and `R`, and morphisms of `D` through `L'` and `R'`,
then morphisms of `C × D` factor through `L.prod L'` and `R.prod R'`. -/
instance HasFactorization.prod {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (L R : MorphismProperty C) (L' R' : MorphismProperty D) [HasFactorization L R]
    [HasFactorization L' R'] : HasFactorization (L.prod L') (R.prod R') where
  nonempty_mapFactorizationData f :=
    let h := factorizationData L R f.1
    let h' := factorizationData L' R' f.2
    ⟨{ Z := (h.Z, h'.Z), i := (h.i, h'.i), p := (h.p, h'.p)
       hi := ⟨h.hi, h'.hi⟩, hp := ⟨h.hp, h'.hp⟩ }⟩

/-- If morphisms of `C j` factor through `L j` and `R j` for every `j`, then morphisms of the
product category factor through the classes defined componentwise by `L` and `R`. -/
instance HasFactorization.pi {J : Type w} {C : J → Type u} [∀ j, Category.{v} (C j)]
    (L R : ∀ j, MorphismProperty (C j)) [∀ j, HasFactorization (L j) (R j)] :
    HasFactorization (MorphismProperty.pi L) (MorphismProperty.pi R) where
  nonempty_mapFactorizationData f :=
    let h j := factorizationData (L j) (R j) (f j)
    ⟨{ Z j := (h j).Z, i j := (h j).i, p j := (h j).p
       fac := by ext j; exact (h j).fac
       hi j := (h j).hi, hp j := (h j).hp }⟩

end CategoryTheory.MorphismProperty

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (F : FunctorialFactorizationData L R)

/-- The endofunctor of `Arrow C` sending an arrow to the first factor `i_f` of its
factorization. It sends a square `φ : f ⟶ g` to the square `i_f ⟶ i_g` with components `φ.left`
and `F.Z.map φ`. -/
@[expose]
def lFun : Arrow C ⥤ Arrow C where
  obj f := Arrow.mk (F.i.app f)
  map φ := Arrow.homMk φ.left (F.Z.map φ) (F.i.naturality φ)

/-- The endofunctor of `Arrow C` sending an arrow to the second factor `p_f` of its
factorization. It sends a square `φ : f ⟶ g` to the square `p_f ⟶ p_g` with components `F.Z.map φ`
and `φ.right`. -/
@[expose]
def rFun : Arrow C ⥤ Arrow C where
  obj f := Arrow.mk (F.p.app f)
  map φ := Arrow.homMk (F.Z.map φ) φ.right (F.p.naturality φ)

/-- The first-factor endofunctor sends `f` to the arrow `i_f`. -/
lemma lFun_obj (f : Arrow C) : (lFun F).obj f = Arrow.mk (F.i.app f) := rfl

@[simp]
lemma lFun_obj_left (f : Arrow C) : ((lFun F).obj f).left = f.left := rfl

@[simp]
lemma lFun_obj_right (f : Arrow C) : ((lFun F).obj f).right = F.Z.obj f := rfl

@[simp]
lemma lFun_obj_hom (f : Arrow C) : ((lFun F).obj f).hom = F.i.app f := rfl

@[simp]
lemma lFun_map_left {f g : Arrow C} (φ : f ⟶ g) : ((lFun F).map φ).left = φ.left := rfl

@[simp]
lemma lFun_map_right {f g : Arrow C} (φ : f ⟶ g) :
    ((lFun F).map φ).right = F.Z.map φ := rfl

/-- The second-factor endofunctor sends `f` to the arrow `p_f`. -/
lemma rFun_obj (f : Arrow C) : (rFun F).obj f = Arrow.mk (F.p.app f) := rfl

@[simp]
lemma rFun_obj_left (f : Arrow C) : ((rFun F).obj f).left = F.Z.obj f := rfl

@[simp]
lemma rFun_obj_right (f : Arrow C) : ((rFun F).obj f).right = f.right := rfl

@[simp]
lemma rFun_obj_hom (f : Arrow C) : ((rFun F).obj f).hom = F.p.app f := rfl

@[simp]
lemma rFun_map_left {f g : Arrow C} (φ : f ⟶ g) :
    ((rFun F).map φ).left = F.Z.map φ := rfl

@[simp]
lemma rFun_map_right {f g : Arrow C} (φ : f ⟶ g) : ((rFun F).map φ).right = φ.right := rfl

/-- The first factor `i_f` has the same domain as `f`. -/
@[simp]
lemma lFun_comp_leftFunc : lFun F ⋙ Arrow.leftFunc = Arrow.leftFunc := rfl

/-- The codomain of the first factor `i_f` is the middle object. -/
@[simp]
lemma lFun_comp_rightFunc : lFun F ⋙ Arrow.rightFunc = F.Z := rfl

/-- The domain of the second factor `p_f` is the middle object. -/
@[simp]
lemma rFun_comp_leftFunc : rFun F ⋙ Arrow.leftFunc = F.Z := rfl

/-- The second factor `p_f` has the same codomain as `f`. -/
@[simp]
lemma rFun_comp_rightFunc : rFun F ⋙ Arrow.rightFunc = Arrow.rightFunc := rfl

/-- The copoint of the first-factor endofunctor. At `f`, it is the square from `i_f` to `f` with
components `𝟙 f.left` and `p_f`; its commutativity is the factorization identity `i_f ≫ p_f = f`. -/
def copoint : lFun F ⟶ 𝟭 (Arrow C) where
  app f := Arrow.homMk (𝟙 f.left) (F.p.app f) (by simp [lFun])
  naturality f g φ := by
    -- The components are built with `Arrow.homMk` between the objects `(lFun F).obj f` and
    -- `f`. These have the expected endpoints only by unfolding `lFun`, so `simp` cannot use
    -- `Arrow.homMk_left` and `Arrow.homMk_right`; the terms below are checked by unfolding
    -- `lFun` and `Arrow.homMk`.
    ext
    · exact (Category.comp_id φ.left).trans (Category.id_comp φ.left).symm
    · exact F.p.naturality φ

/-- The point of the second-factor endofunctor. At `f`, it is the square from `f` to `p_f` with
components `i_f` and `𝟙 f.right`; its commutativity is the factorization identity. -/
def point : 𝟭 (Arrow C) ⟶ rFun F where
  app f := Arrow.homMk (F.i.app f) (𝟙 f.right) (by simp [rFun])
  naturality f g φ := by
    -- The components are built with `Arrow.homMk` between the objects `(rFun F).obj f` and
    -- `f`. These have the expected endpoints only by unfolding `rFun`, so `simp` cannot use
    -- `Arrow.homMk_left` and `Arrow.homMk_right`; the terms below are checked by unfolding
    -- `rFun` and `Arrow.homMk`.
    ext
    · exact F.i.naturality φ
    · exact (Category.comp_id φ.right).trans (Category.id_comp φ.right).symm

@[simp]
lemma copoint_app_left (f : Arrow C) : ((copoint F).app f).left = 𝟙 f.left := (rfl)

@[simp]
lemma copoint_app_right (f : Arrow C) : ((copoint F).app f).right = F.p.app f := (rfl)

@[simp]
lemma point_app_left (f : Arrow C) : ((point F).app f).left = F.i.app f := (rfl)

@[simp]
lemma point_app_right (f : Arrow C) : ((point F).app f).right = 𝟙 f.right := (rfl)

end CategoryTheory.MorphismProperty.FunctorialFactorizationData
