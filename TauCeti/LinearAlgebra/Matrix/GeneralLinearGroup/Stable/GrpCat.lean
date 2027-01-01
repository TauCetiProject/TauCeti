/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.IsLimit
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable

/-!
# The stable general linear group as a colimit of groups

For a ring `A`, not necessarily commutative, the groups `GL (Fin n) A` and the stabilizations
`g ↦ diag(g, 1)` form a functor from `ℕ` to the category of groups. Its colimit is the stable
general linear group `GL_∞(A)`. In this form functors on groups, such as group homology with
trivial coefficients, can be applied to the whole stabilization sequence.

## Main definitions

* `TauCeti.StableGeneralLinearGroup.finiteRankFunctor`: the functor `n ↦ GL (Fin n) A`.
* `TauCeti.StableGeneralLinearGroup.finiteRankCocone`: the cocone of the canonical homomorphisms
  `GL (Fin n) A →* GL_∞(A)`.
* `TauCeti.StableGeneralLinearGroup.isColimitFiniteRankCocone`: this cocone is colimiting.
-/

public section

noncomputable section

open CategoryTheory Limits Matrix

universe u

namespace TauCeti.StableGeneralLinearGroup

variable (A : Type u) [Ring A]

/-- The groups `GL (Fin n) A` with the stabilizations `g ↦ diag(g, 1)`, as a functor of `n`. -/
@[expose, simps]
def finiteRankFunctor : ℕ ⥤ GrpCat.{u} where
  obj n := .of (GL (Fin n) A)
  map f := GrpCat.ofHom (stabilizeGL A (leOfHom f))
  map_id n := GrpCat.hom_ext (stabilizeGL_refl n)
  map_comp f g := GrpCat.hom_ext <| MonoidHom.ext fun u ↦
    (stabilizeGL_stabilizeGL (leOfHom f) (leOfHom g) u).symm

/-- The canonical homomorphisms `GL (Fin n) A →* GL_∞(A)`, as a cocone. -/
@[expose, simps]
def finiteRankCocone : Cocone (finiteRankFunctor A) where
  pt := .of (StableGeneralLinearGroup A)
  ι.app n := GrpCat.ofHom (of A n)
  ι.naturality _ _ f := GrpCat.hom_ext (of_comp_stabilizeGL (leOfHom f))

/-- The stable general linear group is the colimit of the groups `GL (Fin n) A` in the category of
groups. -/
def isColimitFiniteRankCocone : IsColimit (finiteRankCocone A) where
  desc s := GrpCat.ofHom <| lift (A := A) (G := s.pt) (fun n ↦ (s.ι.app n).hom) fun _ _ h u ↦
    ConcreteCategory.congr_hom (s.w (homOfLE h)) u
  fac s n := GrpCat.hom_ext <| MonoidHom.ext fun u ↦
    lift_of (A := A) (G := s.pt) (fun n ↦ (s.ι.app n).hom) _ n u
  uniq s _ hm := GrpCat.hom_ext <| hom_ext fun n ↦ MonoidHom.ext fun u ↦
    (ConcreteCategory.congr_hom (hm n) u).trans
      (lift_of (A := A) (G := s.pt) (fun n ↦ (s.ι.app n).hom) _ n u).symm

end TauCeti.StableGeneralLinearGroup
