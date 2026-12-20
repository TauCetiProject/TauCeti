/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.CategoryTheory.Center.Linear

/-!
# The character of the centre on an object with scalar endomorphisms

Let `C` be an `R`-linear category, and let `X` be an object with an isomorphism of `R`-algebras
`End X ≃ₐ[R] R`. Each element of the centre of `C` acts on `X` by a scalar. This gives a
homomorphism of `R`-algebras from the centre to `R`, the character of `X`. There is at
most one such isomorphism (`AlgEquiv.subsingleton_right`), so the character depends only on `X`.

If `R` is an integral domain, there is a nonzero morphism between two such objects, and the
morphisms between them have no torsion over `R`, then the objects have the same character. Over a
field there is no torsion. An `R`-linear functor that is compatible with two central elements gives
the same value on an object and on its image.

Fargues and Scholze use this character to attach a semisimple Langlands parameter to a Schur object.
The centre receives a homomorphism from the excursion algebra, and the composite with the character
of `X` is a character of the excursion algebra.

## Main declarations

* `AlgEquiv.catCenterCharacter`: the character of an object with scalar endomorphisms.
* `AlgEquiv.catCenter_app_eq_smul`: a central element acts by its character.
* `AlgEquiv.catCenterCharacter_eq_of_ne_zero`: over an integral domain, a nonzero morphism
  identifies characters, if the morphisms have no torsion.
* `CategoryTheory.Functor.catCenterCharacter_map`: compatibility with functors.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Corollary VIII.4.3.
-/

public section

namespace AlgEquiv

open CategoryTheory CatCenter

variable {R C : Type*} [CommSemiring R] [Category* C] [Preadditive C] [Linear R C]

/-- **The character of the centre on an object with scalar endomorphisms.** -/
def catCenterCharacter {X : C} (e : End X ≃ₐ[R] R) : CatCenter C →ₐ[R] R :=
  e.toAlgHom.comp (appAlgHom R X)

@[simp]
theorem catCenterCharacter_apply {X : C} (e : End X ≃ₐ[R] R) (z : CatCenter C) :
    e.catCenterCharacter z = e (appAlgHom R X z) :=
  (rfl)

/-- The character is the only scalar by which a central element acts. -/
theorem catCenterCharacter_eq_iff {X : C} (e : End X ≃ₐ[R] R) (z : CatCenter C) (a : R) :
    e.catCenterCharacter z = a ↔ z.app X = a • 𝟙 X := by
  rw [catCenterCharacter_apply, eq_comm, ← Algebra.algebraMap_self_apply a, e.algebraMap_eq_apply,
    eq_comm, End.ext_iff, End.algebraMap_asHom, appAlgHom_asHom, Algebra.algebraMap_self_apply]

/-- A central element acts on an object with scalar endomorphisms by its character. -/
theorem catCenter_app_eq_smul {X : C} (e : End X ≃ₐ[R] R) (z : CatCenter C) :
    z.app X = e.catCenterCharacter z • 𝟙 X :=
  (e.catCenterCharacter_eq_iff z _).mp rfl

/-- Two objects with scalar endomorphisms have the same character if there is a morphism `f` between
them such that `a • f` determines the scalar `a`. -/
theorem catCenterCharacter_eq_of_smul_left_injective {X Y : C} (e : End X ≃ₐ[R] R)
    (e' : End Y ≃ₐ[R] R) {f : X ⟶ Y} (hf : Function.Injective fun a : R ↦ a • f) :
    e.catCenterCharacter = e'.catCenterCharacter := by
  ext z
  apply hf
  have h := z.naturality f
  rw [e.catCenter_app_eq_smul, e'.catCenter_app_eq_smul, Linear.comp_smul, Linear.smul_comp,
    Category.comp_id, Category.id_comp] at h
  exact h.symm

/-- **A nonzero morphism between two objects with scalar endomorphisms identifies the characters**,
if `R` is a commutative ring without zero divisors and the morphisms between them have no torsion
over `R`. This holds over a field. -/
theorem catCenterCharacter_eq_of_ne_zero {R : Type*} [CommRing R] [IsCancelMulZero R] [Linear R C]
    {X Y : C} (e : End X ≃ₐ[R] R) (e' : End Y ≃ₐ[R] R) [Module.IsTorsionFree R (X ⟶ Y)] {f : X ⟶ Y}
    (hf : f ≠ 0) :
    e.catCenterCharacter = e'.catCenterCharacter :=
  e.catCenterCharacter_eq_of_smul_left_injective e' (smul_left_injective R hf)

end AlgEquiv

namespace CategoryTheory.Functor

variable {R C : Type*} [CommSemiring R] [Category* C] [Preadditive C] [CategoryTheory.Linear R C]

/-- A linear functor that takes the action of `z` on `X` to the action of `w` on its image preserves
the value of the character. -/
theorem catCenterCharacter_map {D : Type*} [Category* D] [Preadditive D]
    [CategoryTheory.Linear R D] (F : C ⥤ D) [F.Linear R] {X : C} (e : End X ≃ₐ[R] R)
    (e' : End (F.obj X) ≃ₐ[R] R)
    {z : CatCenter C} {w : CatCenter D} (h : F.map (z.app X) = w.app (F.obj X)) :
    e'.catCenterCharacter w = e.catCenterCharacter z := by
  rw [AlgEquiv.catCenterCharacter_eq_iff, ← h, e.catCenter_app_eq_smul, F.map_smul, F.map_id]

end CategoryTheory.Functor
