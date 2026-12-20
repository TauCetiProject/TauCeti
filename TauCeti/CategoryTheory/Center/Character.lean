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

If there is a nonzero morphism between two such objects over a field, they have the same character.
An `R`-linear functor that is compatible with two central elements gives the same value on an object
and on its image.

Fargues and Scholze use this character to attach a semisimple Langlands parameter to a Schur object.
The centre receives a homomorphism from the excursion algebra, and the composite with the character
of `X` is a character of the excursion algebra.

## Main declarations

* `CategoryTheory.CatCenter.appAlgHom`: the action of the centre on an object.
* `CategoryTheory.CatCenter.character`: the character of an object with scalar endomorphisms.
* `CategoryTheory.CatCenter.app_eq_character_smul`: a central element acts by its character.
* `CategoryTheory.CatCenter.character_eq_of_ne_zero`: a nonzero morphism identifies characters.
* `CategoryTheory.CatCenter.character_map`: compatibility with functors.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Corollary VIII.4.3.
-/

public section

namespace CategoryTheory.CatCenter

variable {R C : Type*} [CommRing R] [Category* C] [Preadditive C] [Linear R C]

variable (R) in
/-- The action of the centre of a linear category on an object, as a homomorphism of algebras. -/
def appAlgHom (X : C) : CatCenter C →ₐ[R] End X where
  toFun z := .of (z.app X)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' a := by
    ext
    simp [Algebra.algebraMap_eq_smul_one]

@[simp]
theorem appAlgHom_asHom (X : C) (z : CatCenter C) : (appAlgHom R X z).asHom = z.app X :=
  (rfl)

/-- **The character of the centre on an object with scalar endomorphisms.** -/
def character {X : C} (e : End X ≃ₐ[R] R) : CatCenter C →ₐ[R] R :=
  e.toAlgHom.comp (appAlgHom R X)

/-- A central element acts on an object with scalar endomorphisms by its character. -/
theorem app_eq_character_smul {X : C} (e : End X ≃ₐ[R] R) (z : CatCenter C) :
    z.app X = character e z • 𝟙 X := by
  have h : algebraMap R (End X) (character e z) = appAlgHom R X z := by
    rw [← e.symm.commutes]
    exact e.symm_apply_apply _
  have h' := congr($(h).asHom)
  simpa [Algebra.algebraMap_eq_smul_one] using h'.symm

/-- The character is the only scalar by which a central element acts. -/
theorem character_eq_iff {X : C} (e : End X ≃ₐ[R] R) (z : CatCenter C) (a : R) :
    character e z = a ↔ z.app X = a • 𝟙 X := by
  refine ⟨fun h ↦ h ▸ app_eq_character_smul e z, fun h ↦ ?_⟩
  have h' : appAlgHom R X z = algebraMap R (End X) a := by
    ext
    simpa [Algebra.algebraMap_eq_smul_one] using h
  exact (congrArg e h').trans (e.commutes a)

/-- The character does not depend on the isomorphism of the endomorphism algebra with `R`. -/
theorem character_eq_character {X : C} (e e' : End X ≃ₐ[R] R) : character e = character e' :=
  AlgHom.ext fun z ↦ (character_eq_iff e z _).2 (app_eq_character_smul e' z)

/-- Two objects with scalar endomorphisms have the same character if there is a morphism between
them with no scalar in its annihilator. -/
theorem character_eq_of_injective_smul {X Y : C} (e : End X ≃ₐ[R] R) (e' : End Y ≃ₐ[R] R)
    {f : X ⟶ Y} (hf : Function.Injective fun a : R ↦ a • f) : character e = character e' := by
  ext z
  apply hf
  have h := z.naturality f
  rw [app_eq_character_smul e, app_eq_character_smul e', Linear.comp_smul, Linear.smul_comp,
    Category.comp_id, Category.id_comp] at h
  exact h.symm

/-- **A nonzero morphism between two objects with scalar endomorphisms over a field identifies their
characters.** -/
theorem character_eq_of_ne_zero {K C : Type*} [Field K] [Category* C] [Preadditive C] [Linear K C]
    {X Y : C} (e : End X ≃ₐ[K] K) (e' : End Y ≃ₐ[K] K) {f : X ⟶ Y} (hf : f ≠ 0) :
    character e = character e' :=
  by
  refine character_eq_of_injective_smul e e' (f := f) fun a b h ↦ by_contra fun hab ↦ hf ?_
  have h' : (a - b) • f = 0 := by rw [sub_smul, sub_eq_zero]; exact h
  rw [← inv_smul_smul₀ (sub_ne_zero.2 hab) f, h', smul_zero]

/-- A linear functor that takes the action of `z` on `X` to the action of `w` on its image preserves
the value of the character. -/
theorem character_map {D : Type*} [Category* D] [Preadditive D] [Linear R D] (F : C ⥤ D)
    [F.Linear R] {X : C} (e : End X ≃ₐ[R] R) (e' : End (F.obj X) ≃ₐ[R] R)
    {z : CatCenter C} {w : CatCenter D} (h : F.map (z.app X) = w.app (F.obj X)) :
    character e' w = character e z := by
  rw [character_eq_iff, ← h, app_eq_character_smul e, F.map_smul, F.map_id]

end CategoryTheory.CatCenter
