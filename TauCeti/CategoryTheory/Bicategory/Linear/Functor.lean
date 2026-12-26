/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Preadditive.Mat
public import TauCeti.CategoryTheory.Bicategory.Linear.Basic

/-!
# Linear 2-functors

Let `B` and `C` be bicategories whose hom-categories are `R`-linear. A prelax functor
`F : PrelaxFunctor B C`, in particular the prelax functor underlying a pseudofunctor or a strict
pseudofunctor, is *locally `R`-linear* when its action on `2`-morphisms is additive and
`R`-linear, that is, when each functor `F.mapFunctor a b` between hom-categories is `R`-linear.
A locally `R`-linear pseudofunctor is usually called an `R`-linear `2`-functor; these are the
morphisms by which presentations of linear `2`-categories, and their `2`-representations, are
characterized.

## Main definitions

* `CategoryTheory.PrelaxFunctor.LocallyAdditive F`: the action on `2`-morphisms is additive.
* `CategoryTheory.PrelaxFunctor.LocallyLinear R F`: the action of `F` on `2`-morphisms is
  `R`-linear.
* `CategoryTheory.PrelaxFunctor.mapMat_ F a b`: the action of a locally additive `F` on matrices of
  `2`-morphisms, between the additive envelopes `Mat_` of the hom-categories; it expresses that
  a linear `2`-functor sends a matrix of `2`-morphisms to an isomorphism.

## References

* Raphaël Rouquier, *2-Kac–Moody algebras*, arXiv:0812.5023, §2.1: linear `2`-categories.
-/

public section

universe w' w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open Bicategory

variable (R : Type w') [Semiring R]
  {B : Type u₁} [Bicategory.{w₁, v₁} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear R (a ⟶ b)]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear R (a ⟶ b)]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear R (a ⟶ b)]

omit R [∀ a b : B, Linear R (a ⟶ b)] [∀ a b : C, Linear R (a ⟶ b)] in
/-- A prelax functor is locally additive if its action on each hom-category preserves sums. -/
class PrelaxFunctor.LocallyAdditive (F : PrelaxFunctor B C) : Prop where
  /-- The action on `2`-morphisms preserves sums. -/
  map₂_add : ∀ {a b : B} {f g : a ⟶ b} (η θ : f ⟶ g),
    F.map₂ (η + θ) = F.map₂ η + F.map₂ θ := by cat_disch

attribute [simp] PrelaxFunctor.LocallyAdditive.map₂_add

/-- A prelax functor between bicategories with `R`-linear hom-categories is *locally `R`-linear*
if its action on `2`-morphisms is `R`-linear. -/
class PrelaxFunctor.LocallyLinear (F : PrelaxFunctor B C) : Prop
    extends PrelaxFunctor.LocallyAdditive F where
  /-- The action on `2`-morphisms preserves scalar multiples. -/
  map₂_smul : ∀ {a b : B} {f g : a ⟶ b} (r : R) (η : f ⟶ g),
    F.map₂ (r • η) = r • F.map₂ η := by cat_disch

attribute [simp] PrelaxFunctor.LocallyLinear.map₂_smul

namespace PrelaxFunctor

omit R [∀ a b : B, Linear R (a ⟶ b)] [∀ a b : C, Linear R (a ⟶ b)] in
/-- A locally additive functor acts on hom-categories by additive functors. -/
instance LocallyAdditive.mapFunctor_additive (F : PrelaxFunctor B C) [F.LocallyAdditive]
    (a b : B) : (F.mapFunctor a b).Additive where
  map_add := LocallyAdditive.map₂_add _ _

omit R [∀ a b : B, Linear R (a ⟶ b)] [∀ a b : C, Linear R (a ⟶ b)] in
/-- A locally additive functor sends zero `2`-morphisms to zero. -/
@[simp]
theorem LocallyAdditive.map₂_zero (F : PrelaxFunctor B C) [F.LocallyAdditive]
    {a b : B} (f g : a ⟶ b) : F.map₂ (0 : f ⟶ g) = 0 :=
  (F.mapFunctor a b).map_zero f g

omit R [∀ a b : B, Linear R (a ⟶ b)] [∀ a b : C, Linear R (a ⟶ b)] in
/-- A locally additive functor preserves finite sums of `2`-morphisms. -/
@[simp]
theorem LocallyAdditive.map₂_sum (F : PrelaxFunctor B C) [F.LocallyAdditive] {a b : B}
    {f g : a ⟶ b} {ι : Type*} (s : Finset ι) (η : ι → (f ⟶ g)) :
    F.map₂ (∑ i ∈ s, η i) = ∑ i ∈ s, F.map₂ (η i) :=
  (F.mapFunctor a b).map_sum η s

omit R [∀ a b : B, Linear R (a ⟶ b)] [∀ a b : C, Linear R (a ⟶ b)] in
/-- The identity is locally additive. -/
instance LocallyAdditive.id : (PrelaxFunctor.id B).LocallyAdditive where

omit R [∀ a b : B, Linear R (a ⟶ b)] [∀ a b : C, Linear R (a ⟶ b)]
  [∀ a b : D, Linear R (a ⟶ b)] in
/-- Composites of locally additive functors are locally additive. -/
instance LocallyAdditive.comp (F : PrelaxFunctor B C) (G : PrelaxFunctor C D)
    [F.LocallyAdditive] [G.LocallyAdditive] : (F.comp G).LocallyAdditive where
  map₂_add η θ := (congrArg G.map₂ (map₂_add η θ)).trans (map₂_add _ _)

omit R [∀ a b : B, Linear R (a ⟶ b)] [∀ a b : C, Linear R (a ⟶ b)] in
/-- A locally additive functor acts on the additive envelopes `Mat_ (a ⟶ b)` of the hom-categories:
it applies `F.map` to each `1`-morphism of a finite family and `F.map₂` to each entry of a matrix of
`2`-morphisms. When the `2`-morphisms of `B` and of `C` lie in the same universe, this is
`(F.mapFunctor a b).mapMat_`; unlike `CategoryTheory.Functor.mapMat_`, it allows different
universes. -/
@[expose, simps]
def mapMat_ (F : PrelaxFunctor B C) [F.LocallyAdditive] (a b : B) :
    Mat_ (a ⟶ b) ⥤ Mat_ (F.obj a ⟶ F.obj b) where
  obj M := ⟨M.ι, fun i ↦ F.map (M.X i)⟩
  map η i j := F.map₂ (η i j)
  map_id M := by
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · exact (congrArg F.map₂ (Mat_.id_apply_of_ne M i j h)).trans
        ((LocallyAdditive.map₂_zero F _ _).trans (Mat_.id_apply_of_ne _ i j h).symm)
  map_comp η θ := by
    ext i k
    -- The entries of a composite of matrices are sums of composites (`Mat_.comp_apply`).
    simp only [Mat_.comp_apply, LocallyAdditive.map₂_sum, PrelaxFunctor.map₂_comp]
    rfl

omit R [∀ a b : B, Linear R (a ⟶ b)] [∀ a b : C, Linear R (a ⟶ b)] in
/-- The action of a locally additive functor on matrices of `2`-morphisms is additive. -/
instance mapMat_additive (F : PrelaxFunctor B C) [F.LocallyAdditive] (a b : B) :
    (F.mapMat_ a b).Additive where
  map_add {_ _ η θ} := by
    ext i j
    exact LocallyAdditive.map₂_add (η i j) (θ i j)

variable (F : PrelaxFunctor B C) [F.LocallyLinear R]

/-- A locally `R`-linear functor acts on hom-categories by `R`-linear functors. -/
instance LocallyLinear.mapFunctor_linear (a b : B) : (F.mapFunctor a b).Linear R where
  map_smul η r := map₂_smul r η

/-- The identity is locally linear. -/
instance LocallyLinear.id : (PrelaxFunctor.id B).LocallyLinear R where

/-- Composites of locally linear functors are locally linear. -/
instance LocallyLinear.comp (G : PrelaxFunctor C D) [G.LocallyLinear R] :
    (F.comp G).LocallyLinear R where
  toLocallyAdditive := inferInstance
  map₂_smul r η := (congrArg G.map₂ (map₂_smul r η)).trans (map₂_smul r _)

end PrelaxFunctor

/-- The identity pseudofunctor is locally linear. -/
instance Pseudofunctor.id_locallyLinear : (Pseudofunctor.id B).toPrelaxFunctor.LocallyLinear R :=
  inferInstanceAs ((PrelaxFunctor.id B).LocallyLinear R)

/-- The identity strict pseudofunctor is locally linear. -/
instance StrictPseudofunctor.id_locallyLinear :
    (StrictPseudofunctor.id B).toPrelaxFunctor.LocallyLinear R :=
  inferInstanceAs ((PrelaxFunctor.id B).LocallyLinear R)

omit R [∀ a b : B, Linear R (a ⟶ b)] [∀ a b : C, Linear R (a ⟶ b)]
  [∀ a b : D, Linear R (a ⟶ b)] in
/-- Composites of locally additive pseudofunctors are locally additive. -/
instance Pseudofunctor.comp_locallyAdditive (F : B ⥤ᵖ C) (G : C ⥤ᵖ D)
    [F.toPrelaxFunctor.LocallyAdditive] [G.toPrelaxFunctor.LocallyAdditive] :
    (F.comp G).toPrelaxFunctor.LocallyAdditive :=
  inferInstanceAs ((F.toPrelaxFunctor.comp G.toPrelaxFunctor).LocallyAdditive)

omit R [∀ a b : B, Linear R (a ⟶ b)] [∀ a b : C, Linear R (a ⟶ b)]
  [∀ a b : D, Linear R (a ⟶ b)] in
/-- Composites of locally additive strict pseudofunctors are locally additive. -/
instance StrictPseudofunctor.comp_locallyAdditive (F : StrictPseudofunctor B C)
    (G : StrictPseudofunctor C D)
    [F.toPrelaxFunctor.LocallyAdditive] [G.toPrelaxFunctor.LocallyAdditive] :
    (F.comp G).toPrelaxFunctor.LocallyAdditive :=
  inferInstanceAs ((F.toPrelaxFunctor.comp G.toPrelaxFunctor).LocallyAdditive)

/-- Composites of locally linear pseudofunctors are locally linear. -/
instance Pseudofunctor.comp_locallyLinear (F : B ⥤ᵖ C) (G : C ⥤ᵖ D)
    [F.toPrelaxFunctor.LocallyLinear R] [G.toPrelaxFunctor.LocallyLinear R] :
    (F.comp G).toPrelaxFunctor.LocallyLinear R :=
  inferInstanceAs ((F.toPrelaxFunctor.comp G.toPrelaxFunctor).LocallyLinear R)

/-- Composites of locally linear strict pseudofunctors are locally linear. -/
instance StrictPseudofunctor.comp_locallyLinear (F : StrictPseudofunctor B C)
    (G : StrictPseudofunctor C D)
    [F.toPrelaxFunctor.LocallyLinear R] [G.toPrelaxFunctor.LocallyLinear R] :
    (F.comp G).toPrelaxFunctor.LocallyLinear R :=
  inferInstanceAs ((F.toPrelaxFunctor.comp G.toPrelaxFunctor).LocallyLinear R)

end CategoryTheory
