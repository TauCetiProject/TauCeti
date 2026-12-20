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
homomorphism of `R`-algebras from the centre to `R`, the character of `X`. The isomorphism `End X
≃ₐ[R] R` is unique when it exists, so the character depends only on `X`.

If there is a nonzero morphism between two such objects, and the morphisms between them have no
torsion over `R`, then the objects have the same character. Over a field there is no torsion.
An `R`-linear functor that is compatible with two central elements gives the same value on an object
and on its image.

Fargues and Scholze use this character to attach a semisimple Langlands parameter to a Schur object.
The centre receives a homomorphism from the excursion algebra, and the composite with the character
of `X` is a character of the excursion algebra.

## Main declarations

* `CategoryTheory.CatCenter.character`: the character of an object with scalar endomorphisms.
* `CategoryTheory.CatCenter.app_eq_character_smul`: a central element acts by its character.
* `CategoryTheory.CatCenter.character_eq_of_ne_zero`: a nonzero morphism identifies characters, if
  there is no torsion.
* `CategoryTheory.CatCenter.character_map`: compatibility with functors.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Corollary VIII.4.3.
-/

public section

namespace CategoryTheory.CatCenter

variable {R C : Type*} [CommSemiring R] [Category* C] [Preadditive C] [Linear R C]

/-- **The character of the centre on an object with scalar endomorphisms.** -/
def character {X : C} (e : End X ≃ₐ[R] R) : CatCenter C →ₐ[R] R :=
  e.toAlgHom.comp (appAlgHom R X)

@[simp]
theorem character_apply {X : C} (e : End X ≃ₐ[R] R) (z : CatCenter C) :
    character e z = e (appAlgHom R X z) :=
  (rfl)

/-- A central element acts on an object with scalar endomorphisms by its character. -/
theorem app_eq_character_smul {X : C} (e : End X ≃ₐ[R] R) (z : CatCenter C) :
    z.app X = character e z • 𝟙 X := by
  have h : algebraMap R (End X) (character e z) = appAlgHom R X z := by
    rw [← e.symm.commutes, character_apply, Algebra.algebraMap_self_apply, e.symm_apply_apply]
  have h' := congr($(h).asHom)
  simpa [Algebra.algebraMap_eq_smul_one] using h'.symm

/-- The character is the only scalar by which a central element acts. -/
theorem character_eq_iff {X : C} (e : End X ≃ₐ[R] R) (z : CatCenter C) (a : R) :
    character e z = a ↔ z.app X = a • 𝟙 X := by
  refine ⟨fun h ↦ h ▸ app_eq_character_smul e z, fun h ↦ ?_⟩
  have h' : appAlgHom R X z = algebraMap R (End X) a := by
    ext
    simpa [Algebra.algebraMap_eq_smul_one] using h
  rw [character_apply, h', e.commutes, Algebra.algebraMap_self_apply]

/-- The character does not depend on the isomorphism of the endomorphism algebra with `R`. -/
theorem character_eq_character {X : C} (e e' : End X ≃ₐ[R] R) : character e = character e' :=
  AlgHom.ext fun z ↦ (character_eq_iff e z _).2 (app_eq_character_smul e' z)

/-- Two objects with scalar endomorphisms have the same character if there is a morphism `f` between
them such that `a • f` determines the scalar `a`. -/
theorem character_eq_of_smul_left_injective {X Y : C} (e : End X ≃ₐ[R] R) (e' : End Y ≃ₐ[R] R)
    {f : X ⟶ Y} (hf : Function.Injective fun a : R ↦ a • f) : character e = character e' := by
  ext z
  apply hf
  have h := z.naturality f
  rw [app_eq_character_smul e, app_eq_character_smul e', Linear.comp_smul, Linear.smul_comp,
    Category.comp_id, Category.id_comp] at h
  exact h.symm

/-- **A nonzero morphism between two objects with scalar endomorphisms identifies the characters**,
if the morphisms between them have no torsion over `R`. This holds over a field. -/
theorem character_eq_of_ne_zero {R : Type*} [CommRing R] [IsCancelMulZero R] [Linear R C] {X Y : C}
    (e : End X ≃ₐ[R] R) (e' : End Y ≃ₐ[R] R) [Module.IsTorsionFree R (X ⟶ Y)] {f : X ⟶ Y}
    (hf : f ≠ 0) :
    character e = character e' :=
  character_eq_of_smul_left_injective e e' (smul_left_injective R hf)

/-- A linear functor that takes the action of `z` on `X` to the action of `w` on its image preserves
the value of the character. -/
theorem character_map {D : Type*} [Category* D] [Preadditive D] [Linear R D] (F : C ⥤ D)
    [F.Linear R] {X : C} (e : End X ≃ₐ[R] R) (e' : End (F.obj X) ≃ₐ[R] R)
    {z : CatCenter C} {w : CatCenter D} (h : F.map (z.app X) = w.app (F.obj X)) :
    character e' w = character e z := by
  rw [character_eq_iff, ← h, app_eq_character_smul e, F.map_smul, F.map_id]

end CategoryTheory.CatCenter
