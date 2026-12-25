/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import TauCeti.CategoryTheory.Pi.Basic

/-!
# Multilinear functors out of a product of categories

Let `C : J → Type*` be a family of `R`-linear categories and `D` an `R`-linear category. A morphism
`X ⟶ Y` of the product category `∀ j, C j` is a tuple of morphisms `X j ⟶ Y j`, so the action of a
functor `Φ : (∀ j, C j) ⥤ D` on morphisms is a function of several variables. The functor is
`R`-multilinear (`CategoryTheory.Functor.Multilinear`) when this function is `R`-linear in each
entry of the tuple, the others being fixed. Tensor products of several variables, such as the
`n`-fold tensor functor of a linear functor into a monoidal category with bilinear tensor product,
are the motivating examples.

For such a functor, `Φ.map` is bundled as a multilinear map
(`CategoryTheory.Functor.mapMultilinearMap`), so that Mathlib's API for multilinear maps applies:
`Φ.map` sends a tuple of sums to the sum over all choices of one summand in each entry
(`MultilinearMap.map_sum`), and vanishes on tuples with a zero entry
(`MultilinearMap.map_coord_zero`). It sends a tuple of scalar multiples of identities to the
product of the scalars (`CategoryTheory.Functor.map_pi_smul_id`). These are the computations
through which a natural transformation between multilinear functors is determined by, and can be
built from, its components at tuples of simple objects.

## Main declarations

* `CategoryTheory.Functor.Multilinear`: a functor out of a product category that is `R`-linear
  in each entry of a tuple of morphisms;
* `CategoryTheory.Functor.mapMultilinearMap`: its action on morphisms, as a multilinear map;
* `CategoryTheory.Functor.instMultilinearEval`: the evaluation functor is multilinear when there is
  only one index;
* `CategoryTheory.Functor.instMultilinearComp`: multilinearity is preserved by composing with an
  `R`-linear functor.
-/

public section

open CategoryTheory

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor

section Semiring

variable (R : Type*) [Semiring R] {J : Type w} {C : J → Type u₁} [∀ j, Category.{v₁} (C j)]
  [∀ j, Preadditive (C j)] [∀ j, CategoryTheory.Linear R (C j)]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [CategoryTheory.Linear R D]

/-- A functor `Φ : (∀ j, C j) ⥤ D` out of a product of `R`-linear categories is `R`-multilinear
when its action on morphisms is `R`-linear in each entry of a tuple of morphisms, the other
entries being fixed. -/
class Multilinear (Φ : (∀ j, C j) ⥤ D) : Prop where
  /-- `Φ.map` is additive in each entry of a tuple of morphisms. -/
  map_update_add [DecidableEq J] {X Y : ∀ j, C j} (f : ∀ j, X j ⟶ Y j) (j : J)
    (g h : X j ⟶ Y j) :
    Φ.map (Function.update f j (g + h)) =
      Φ.map (Function.update f j g) + Φ.map (Function.update f j h)
  /-- `Φ.map` commutes with scalar multiplication in each entry of a tuple of morphisms. -/
  map_update_smul [DecidableEq J] {X Y : ∀ j, C j} (f : ∀ j, X j ⟶ Y j) (j : J) (r : R)
    (g : X j ⟶ Y j) :
    Φ.map (Function.update f j (r • g)) = r • Φ.map (Function.update f j g)

variable (Φ : (∀ j, C j) ⥤ D) [Φ.Multilinear R]

/-- The action on morphisms of an `R`-multilinear functor, as a multilinear map from tuples of
morphisms `X j ⟶ Y j` to morphisms `Φ.obj X ⟶ Φ.obj Y`. -/
def mapMultilinearMap (X Y : ∀ j, C j) :
    (∀ j, X j ⟶ Y j) →ₘₗ[R] (Φ.obj X ⟶ Φ.obj Y) where
  toFun f := Φ.map f
  map_update_add' f j g h := Multilinear.map_update_add (R := R) f j g h
  map_update_smul' f j r g := Multilinear.map_update_smul f j r g

@[simp]
theorem mapMultilinearMap_apply (X Y : ∀ j, C j) (f : ∀ j, X j ⟶ Y j) :
    Φ.mapMultilinearMap R X Y f = Φ.map f :=
  (rfl)

/-- Evaluation at an entry `j` is `R`-multilinear when `j` is the only index. With
`CategoryTheory.Functor.instMultilinearComp`, an `R`-linear functor on `C j` is a multilinear
functor of a family of one object. -/
instance instMultilinearEval [Subsingleton J] (j : J) : (Pi.eval C j).Multilinear R where
  map_update_add f i g h := by
    obtain rfl := Subsingleton.elim i j
    simp
  map_update_smul f i r g := by
    obtain rfl := Subsingleton.elim i j
    simp

/-- Composing an `R`-multilinear functor with an `R`-linear functor gives an `R`-multilinear
functor. -/
instance instMultilinearComp {E : Type u₃} [Category.{v₃} E] [Preadditive E]
    [CategoryTheory.Linear R E] (G : D ⥤ E) [G.Additive] [G.Linear R] : (Φ ⋙ G).Multilinear R where
  map_update_add f j g h := by
    simp only [comp_map, Multilinear.map_update_add (R := R), G.map_add]
  map_update_smul f j r g := by
    simp only [comp_map, Multilinear.map_update_smul, G.map_smul]

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R] {J : Type w} [Fintype J] {C : J → Type u₁}
  [∀ j, Category.{v₁} (C j)] [∀ j, Preadditive (C j)] [∀ j, CategoryTheory.Linear R (C j)]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [CategoryTheory.Linear R D]
  (Φ : (∀ j, C j) ⥤ D) [Φ.Multilinear R]

/-- An `R`-multilinear functor sends a tuple of scalar multiples of identities to the product of
the scalars times the identity. -/
@[simp]
theorem map_pi_smul_id (X : ∀ j, C j) (c : J → R) :
    Φ.map (fun j ↦ c j • 𝟙 (X j)) = (∏ j, c j) • 𝟙 (Φ.obj X) := by
  rw [← mapMultilinearMap_apply R, MultilinearMap.map_smul_univ, mapMultilinearMap_apply,
    map_pi_id]
  simp only [RingHom.id_apply]

end CommSemiring

end CategoryTheory.Functor
