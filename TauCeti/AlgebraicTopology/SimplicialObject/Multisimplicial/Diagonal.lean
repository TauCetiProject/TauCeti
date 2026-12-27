/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Whiskering

/-!
# The diagonal of a multisimplicial object

For any type of directions and any target category, `multisimplicialDiagonal` restricts a
diagram to the constant degree tuples. For a multisimplicial set, an element of degree
one at `i` and zero elsewhere gives an edge of the diagonal. With decidable equality
on the directions, `directionEdgeMap` inserts the degeneracies in the other coordinates.
The lemma `map_directionEdgeMap_comp_multisimplicialDiagonal_obj_δ` identifies both
endpoints with the corresponding faces in direction `i`.

These edges let us impose conditions on a map out of the diagonal, for example that
it sends edges in chosen directions to functors admitting adjoints.

## References

* Y. Liu and W. Zheng, *Enhanced six operations and base change theorem for higher
  Artin stacks*, arXiv:1211.5948v4, Proposition 2.2.4 and Remark 2.2.5 apply direction
  conditions in the construction of partial adjoints.
* `CategoryTheory.SimplicialObject.diag` for the bisimplicial case.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v w

namespace CategoryTheory.SimplicialObject

variable (I : Type u) (C : Type v) [Category.{w} C]

/-- Restriction to the constant tuples of simplex degrees and simplex maps. -/
-- The composite with the edge map needs the diagonal object in degree one by definition.
@[expose]
def multisimplicialDiagonal : ((I → SimplexCategoryᵒᵖ) ⥤ C) ⥤ SimplicialObject C :=
  (Functor.whiskeringLeft _ _ C).obj (Functor.pi' fun _ : I => 𝟭 SimplexCategoryᵒᵖ)

variable {I C}

-- Whiskering by the tuple of identity functors evaluates definitionally on constant tuples.
@[simp]
lemma multisimplicialDiagonal_obj_obj (X : (I → SimplexCategoryᵒᵖ) ⥤ C)
    (n : SimplexCategoryᵒᵖ) :
    ((multisimplicialDiagonal I C).obj X).obj n = X.obj (fun _ => n) := rfl

@[simp]
lemma multisimplicialDiagonal_obj_map (X : (I → SimplexCategoryᵒᵖ) ⥤ C)
    {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    ((multisimplicialDiagonal I C).obj X).map f = X.map (fun _ => f) := rfl

@[simp]
lemma multisimplicialDiagonal_map_app {X Y : (I → SimplexCategoryᵒᵖ) ⥤ C}
    (φ : X ⟶ Y) (n : SimplexCategoryᵒᵖ) :
    ((multisimplicialDiagonal I C).map φ).app n = φ.app (fun _ => n) := rfl

/-- A face of the diagonal takes the same face in every direction. -/
@[simp]
lemma multisimplicialDiagonal_obj_δ (X : (I → SimplexCategoryᵒᵖ) ⥤ C)
    {n : ℕ} (k : Fin (n + 2)) :
    ((multisimplicialDiagonal I C).obj X).δ k = X.map (fun _ => (SimplexCategory.δ k).op) := by
  rw [δ_def, multisimplicialDiagonal_obj_map]

variable [DecidableEq I]

/-- The degree tuple with degree one at `i` and zero elsewhere. -/
def directionDegree (i j : I) : SimplexCategoryᵒᵖ :=
  if j = i then op ⦋1⦌ else op ⦋0⦌

@[simp]
lemma directionDegree_self (i : I) : directionDegree i i = op ⦋1⦌ := by
  simp [directionDegree]

@[simp]
lemma directionDegree_of_ne {i j : I} (h : j ≠ i) : directionDegree i j = op ⦋0⦌ := by
  simp [directionDegree, h]

/-- The identity at `i` and the unique degeneracy from degree zero elsewhere. -/
def directionEdgeMap (i : I) : directionDegree i ⟶ (fun _ => op ⦋1⦌) := fun j =>
  if h : j = i then
    eqToHom ((congrArg (directionDegree i) h).trans (directionDegree_self i))
  else eqToHom (directionDegree_of_ne h) ≫ (SimplexCategory.σ 0).op

@[simp]
lemma directionEdgeMap_self (i : I) :
    directionEdgeMap i i = eqToHom (directionDegree_self i) := by
  rw [directionEdgeMap, dite_eq_left rfl]

@[simp]
lemma directionEdgeMap_of_ne {i j : I} (h : j ≠ i) :
    directionEdgeMap i j = eqToHom (directionDegree_of_ne h) ≫ (SimplexCategory.σ 0).op := by
  rw [directionEdgeMap, dite_eq_right h]

/-- The face indexed by `k` in direction `i` and the identity elsewhere. -/
def directionFace (i : I) (k : Fin 2) : directionDegree i ⟶ (fun _ => op ⦋0⦌) := fun j =>
  if h : j = i then
    eqToHom ((congrArg (directionDegree i) h).trans (directionDegree_self i)) ≫
      (SimplexCategory.δ k).op
  else eqToHom (directionDegree_of_ne h)

@[simp]
lemma directionFace_self (i : I) (k : Fin 2) :
    directionFace i k i = eqToHom (directionDegree_self i) ≫ (SimplexCategory.δ k).op := by
  rw [directionFace, dite_eq_left rfl]

@[simp]
lemma directionFace_of_ne {i j : I} (h : j ≠ i) (k : Fin 2) :
    directionFace i k j = eqToHom (directionDegree_of_ne h) := by
  rw [directionFace, dite_eq_right h]

/-- Both faces of a diagonal edge obtained from direction `i` agree with the corresponding
faces in direction `i`. -/
-- Simplify the composite before the diagonal face rewrites to a map of a constant tuple.
@[reassoc (attr := simp↓)]
lemma map_directionEdgeMap_comp_multisimplicialDiagonal_obj_δ
    (X : (I → SimplexCategoryᵒᵖ) ⥤ C) (i : I) (k : Fin 2) :
    X.map (directionEdgeMap i) ≫ ((multisimplicialDiagonal I C).obj X).δ k =
      X.map (directionFace i k) := by
  rw [multisimplicialDiagonal_obj_δ]
  -- The target of the composite is still the diagonal object in degree zero.
  -- It is definitionally X.obj of the constant zero tuple, but rw cannot match it
  -- at its default transparency. Apply the composition law with explicit maps.
  refine (X.map_comp (directionEdgeMap i) (fun _ => (SimplexCategory.δ k).op)).symm.trans ?_
  apply congrArg X.map
  apply Pi.ext
  intro j
  rw [Pi.comp_apply]
  by_cases h : j = i
  · subst j
    rw [directionEdgeMap_self, directionFace_self]
  · rw [directionEdgeMap_of_ne h, directionFace_of_ne h, Category.assoc]
    rw [← op_comp, SimplexCategory.hom_zero_zero (SimplexCategory.δ k ≫ SimplexCategory.σ 0)]
    rw [op_id, Category.comp_id]

end CategoryTheory.SimplicialObject
