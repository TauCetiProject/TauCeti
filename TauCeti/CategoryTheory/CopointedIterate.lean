/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Iterating a construction that maps to its input

Let `F` be a construction on the objects of a category `C`, not assumed functorial, which comes
with a morphism `ε X : F X ⟶ X` for every object `X`. Blowing up a canonically chosen centre,
taking the Nash blowup and taking the normalization of a scheme are of this kind. Its iterates
`F (F (⋯ (F X)))` form a tower over `X`, and this file constructs the tower with its composite
maps to `X`.

The object `TauCeti.iterateObj F X i` is `F^[i] X` (`TauCeti.iterateObj_eq_iterate`). It is defined
by the recursion `X⁽ⁱ⁺¹⁾ = F X⁽ⁱ⁾`, while `F^[i + 1] X` unfolds to `F^[i] (F X)`; with the recursion
used here the last map `ε X⁽ⁱ⁾ : X⁽ⁱ⁺¹⁾ ⟶ X⁽ⁱ⁾` of the tower has the right type definitionally.

## Main definitions

* `TauCeti.iterateObj F X i`: the `i`-th iterate of `X`.
* `TauCeti.iterateHom ε X i`: the composite map from the `i`-th iterate of `X` to `X`.
* `TauCeti.iterateAddIso F X i j`: the `j`-th iterate of the `i`-th iterate is the `(i + j)`-th.

## Main results

* `TauCeti.iterateObj_eq_iterate`: the iterates are the values of Mathlib's `F^[i]`.
* `TauCeti.iterateAddIso_hom_iterateHom`: `TauCeti.iterateAddIso` is compatible with the maps to
  `X`.
* `TauCeti.iterateHom_mem`: a multiplicative property of morphisms holds for the maps from the
  iterates to `X` if it holds for each map `ε X⁽ⁱ⁾` of the tower.
-/

public section

open CategoryTheory

namespace TauCeti

universe v u

section Obj

variable {C : Type u} (F : C → C)

/-- The `i`-th iterate of an object `X` under a construction `F` on objects, defined by the
recursion `X⁽⁰⁾ = X` and `X⁽ⁱ⁺¹⁾ = F X⁽ⁱ⁾`. -/
@[expose]
def iterateObj (X : C) : ℕ → C
  | 0 => X
  | i + 1 => F (iterateObj X i)

@[simp]
theorem iterateObj_zero (X : C) : iterateObj F X 0 = X :=
  rfl

@[simp]
theorem iterateObj_succ (X : C) (i : ℕ) : iterateObj F X (i + 1) = F (iterateObj F X i) :=
  rfl

/-- The iterates are the values of the iterated function `F^[i]`. -/
theorem iterateObj_eq_iterate (X : C) (i : ℕ) : iterateObj F X i = F^[i] X := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterateObj_succ, ih, Function.iterate_succ_apply']

/-- The `j`-th iterate of the `i`-th iterate is the `(i + j)`-th iterate. -/
theorem iterateObj_iterateObj (X : C) (i j : ℕ) :
    iterateObj F (iterateObj F X i) j = iterateObj F X (i + j) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg F ih

end Obj

variable {C : Type u} [Category.{v} C] (F : C → C)

/-- The identification of the `j`-th iterate of the `i`-th iterate with the `(i + j)`-th
iterate. -/
def iterateAddIso (X : C) (i j : ℕ) :
    iterateObj F (iterateObj F X i) j ≅ iterateObj F X (i + j) :=
  eqToIso (iterateObj_iterateObj F X i j)

variable {F} (ε : ∀ X, F X ⟶ X)

/-- The composite map `X⁽ⁱ⁾ ⟶ X⁽ⁱ⁻¹⁾ ⟶ ⋯ ⟶ X` from the `i`-th iterate of `X` to `X`, for a
construction `F` on objects with maps `ε X : F X ⟶ X`. -/
def iterateHom (X : C) : ∀ i, iterateObj F X i ⟶ X
  | 0 => 𝟙 X
  | i + 1 => ε (iterateObj F X i) ≫ iterateHom X i

@[simp]
theorem iterateHom_zero (X : C) : iterateHom ε X 0 = 𝟙 X :=
  (rfl)

@[simp]
theorem iterateHom_succ (X : C) (i : ℕ) :
    iterateHom ε X (i + 1) = ε (iterateObj F X i) ≫ iterateHom ε X i :=
  (rfl)

/-- A property of morphisms that contains the identities and is stable under composition holds for
the map from every iterate of `X` to `X` if it holds for each map `ε X⁽ⁱ⁾ : X⁽ⁱ⁺¹⁾ ⟶ X⁽ⁱ⁾` of the
tower. For the map `ε X⁽ⁱ⁾` one may assume that the property holds for `X⁽ⁱ⁾ ⟶ X`. -/
theorem iterateHom_mem (P : MorphismProperty C) [P.IsMultiplicative] (X : C)
    (h : ∀ i, P (iterateHom ε X i) → P (ε (iterateObj F X i))) (i : ℕ) :
    P (iterateHom ε X i) := by
  induction i with
  | zero => exact P.id_mem X
  | succ i ih => exact P.comp_mem _ _ (h i ih) ih

/-- The identification of the `j`-th iterate of `X⁽ⁱ⁾` with `X⁽ⁱ⁺ʲ⁾` is compatible with the maps to
`X`. -/
@[reassoc (attr := simp)]
theorem iterateAddIso_hom_iterateHom (X : C) (i j : ℕ) :
    (iterateAddIso F X i j).hom ≫ iterateHom ε X (i + j) =
      iterateHom ε (iterateObj F X i) j ≫ iterateHom ε X i := by
  -- The maps `ε` commute with the identifications of equal objects.
  have hε {A B : C} (h : A = B) : eqToHom (congrArg F h) ≫ ε B = ε A ≫ eqToHom h := by
    subst h
    simp
  rw [iterateAddIso, eqToIso.hom]
  induction j with
  | zero => rfl
  | succ j ih =>
    -- Both sides unfold by `iterateHom_succ`, which holds by definition.
    exact ((reassoc_of% hε (iterateObj_iterateObj F X i j)) (iterateHom ε X (i + j))).trans
      ((congrArg (ε _ ≫ ·) ih).trans (Category.assoc _ _ _).symm)

end TauCeti
