/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Discrete pullback-fibrations over the arrow category

A functor `P : A ⥤ Arrow C` presents the objects of `A` as maps of `C` with extra structure. It is
a *discrete pullback-fibration* when this structure can be pulled back in exactly one way along
every pullback square of `C`, and the resulting map of `A` is cartesian. Typical examples are the
forgetful functors from maps with a chosen section and, more generally, from the algebras of the
right half of an algebraic weak factorization system.

## References

* J. Bourke and R. Garner, *Algebraic weak factorisation systems I: accessible AWFS*,
  J. Pure Appl. Algebra 220 (2016), §3.4.
-/

public section

universe v v' u u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {A : Type u'} [Category.{v'} A]

namespace Functor

/-- A functor `P : A ⥤ Arrow C` is a *discrete pullback-fibration* when every pullback square
`φ : f ⟶ P a` has a unique lift to a map of `A` with codomain `a`, and this lift is cartesian.
The lift is strict: its domain lies over `f` on the nose. -/
structure IsDiscretePullbackFibration (P : A ⥤ Arrow C) : Prop where
  /-- A pullback square into the image of `a` has a unique lift with codomain `a`. -/
  existsUnique_isHomLift {f : Arrow C} {a : A} (φ : f ⟶ P.obj a)
    (hφ : IsPullback φ.left f.hom (P.obj a).hom φ.right) : ∃! ψ : Over a, P.IsHomLift φ ψ.hom
  /-- The lifts of pullback squares are cartesian. -/
  isStronglyCartesian {f : Arrow C} {a b : A} (φ : f ⟶ P.obj a)
    (hφ : IsPullback φ.left f.hom (P.obj a).hom φ.right) (ψ : b ⟶ a) [P.IsHomLift φ ψ] :
    P.IsStronglyCartesian φ ψ

namespace IsDiscretePullbackFibration

variable {P : A ⥤ Arrow C} (hP : P.IsDiscretePullbackFibration)
include hP

/-- A map of `A` lying over a pullback square is cartesian. -/
lemma isStronglyCartesian_map {a b : A} (ψ : b ⟶ a)
    (hψ : IsPullback (P.map ψ).left (P.obj b).hom (P.obj a).hom (P.map ψ).right) :
    P.IsStronglyCartesian (P.map ψ) ψ :=
  hP.isStronglyCartesian _ hψ ψ

/-- An arrow carrying a pullback square to the image of `a` underlies an object of `A`, and the
square underlies a map of `A`. -/
lemma exists_map_eq {f : Arrow C} {a : A} (φ : f ⟶ P.obj a)
    (hφ : IsPullback φ.left f.hom (P.obj a).hom φ.right) :
    ∃ (b : A) (ψ : b ⟶ a) (h : P.obj b = f), P.map ψ = eqToHom h ≫ φ := by
  obtain ⟨ψ, hψ, -⟩ := hP.existsUnique_isHomLift φ hφ
  exact ⟨ψ.left, ψ.hom, IsHomLift.domain_eq P φ ψ.hom, by simpa using IsHomLift.fac' P φ ψ.hom⟩

/-- Two maps of `A` with the same codomain `a` that lie over the same pullback square are equal. -/
lemma over_mk_eq_over_mk {f : Arrow C} {a b b' : A} (φ : f ⟶ P.obj a)
    (hφ : IsPullback φ.left f.hom (P.obj a).hom φ.right) (ψ : b ⟶ a) (ψ' : b' ⟶ a)
    [hψ : P.IsHomLift φ ψ] [hψ' : P.IsHomLift φ ψ'] : Over.mk ψ = Over.mk ψ' :=
  (hP.existsUnique_isHomLift φ hφ).unique hψ hψ'

end IsDiscretePullbackFibration

end Functor

end CategoryTheory
