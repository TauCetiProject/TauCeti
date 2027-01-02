/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.CommutativeSquares
public import TauCeti.CategoryTheory.DoubleCategory.Functor

/-!
# The double functor of commutative squares induced by a functor

A functor `F : C ⥤ D` sends commutative squares of `C` to commutative squares of `D`, and so
induces a strict double functor `F.mapCommutativeSquares` between the double categories of
commutative squares, written `Sq(F) : Sq(C) ⥤ Sq(D)` by Bourke and Garner. It is `F` on objects,
on horizontal edges and on vertical edges, and Mathlib's `CategoryTheory.CommSq.map` on cells.

The construction is functorial: it sends the identity functor to the identity double functor and a
composite of functors to the composite of double functors, as equalities of strict double functors.

## Main declarations

* `CategoryTheory.Functor.mapCommutativeSquares`: the strict double functor `Sq(F)`.
* `CategoryTheory.Functor.mapCommutativeSquares_id` and
  `CategoryTheory.Functor.mapCommutativeSquares_comp`: functoriality in `F`.

## References

* J. Bourke and R. Garner, *Algebraic weak factorisation systems I: Accessible AWFS*, Journal of
  Pure and Applied Algebra **220** (2016), 108–147; arXiv:1412.6559, Section 2.8.
-/

@[expose] public section

universe v₁ v₂ v₃ u₁ u₂ u₃

open TauCeti TauCeti.StrictDoubleCategory

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- The strict double functor `Sq(F)` from the commutative squares of `C` to those of `D` induced
by a functor `F : C ⥤ D`: it is `F` on objects and on edges in both directions, and sends a
commutative square to its image under `F`. -/
noncomputable def mapCommutativeSquares (F : C ⥤ D) :
    StrictDoubleFunctor (commutativeSquares C) (commutativeSquares D) where
  obj := F.obj
  hMap := F.map
  hMap_id := F.map_id
  hMap_comp := F.map_comp
  vMap := F.map
  vMap_id := F.map_id
  vMap_comp := F.map_comp
  map α := (commutativeSquares.cellEquiv _ _ _ _).symm
    ((commutativeSquares.cellEquiv _ _ _ _ α).map F)
  map_hId _ := Subsingleton.elim _ _
  map_vId _ := Subsingleton.elim _ _
  map_hComp _ _ := Subsingleton.elim _ _
  map_vComp _ _ := Subsingleton.elim _ _

@[simp]
theorem mapCommutativeSquares_obj (F : C ⥤ D) (a : C) :
    F.mapCommutativeSquares.obj a = F.obj a :=
  rfl

@[simp]
theorem mapCommutativeSquares_hMap (F : C ⥤ D) {a b : C} (f : a ⟶ b) :
    F.mapCommutativeSquares.hMap f = F.map f :=
  rfl

@[simp]
theorem mapCommutativeSquares_vMap (F : C ⥤ D) {a b : C} (f : a ⟶ b) :
    F.mapCommutativeSquares.vMap f = F.map f :=
  rfl

/-- The horizontal edge functor of `Sq(F)` is `F`. -/
@[simp]
theorem mapCommutativeSquares_hFunctor (F : C ⥤ D) : F.mapCommutativeSquares.hFunctor = F :=
  rfl

/-- The vertical edge functor of `Sq(F)` is `F`. -/
@[simp]
theorem mapCommutativeSquares_vFunctor (F : C ⥤ D) : F.mapCommutativeSquares.vFunctor = F :=
  rfl

/-- `Sq` sends the identity functor to the identity double functor. -/
@[simp]
theorem mapCommutativeSquares_id :
    (𝟭 C).mapCommutativeSquares = StrictDoubleFunctor.id (commutativeSquares C) :=
  StrictDoubleFunctor.ext_of_subsingleton_cell (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- `Sq` sends a composite of functors to the composite of double functors. -/
@[simp]
theorem mapCommutativeSquares_comp (F : C ⥤ D) (G : D ⥤ E) :
    (F ⋙ G).mapCommutativeSquares = F.mapCommutativeSquares.comp G.mapCommutativeSquares :=
  StrictDoubleFunctor.ext_of_subsingleton_cell (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

end CategoryTheory.Functor
