/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import TauCeti.AlgebraicTopology.SimplicialObject.Multisimplicial.Diagonal

/-!
# Direction squares in a multisimplicial diagonal

Let the directions have decidable equality. For two distinct directions `i` and `j`,
`directionSquareDegree i j` has degree one in both directions and zero elsewhere.
For a multisimplicial set, `directionSquare` sends an element in this degree to a
simplicial square in its diagonal. The map `directionSquareMap` evaluates its simplices.

For either choice of a direction to retain, `directionSquareFace` takes a face in
the other direction. The lemma `directionSquare_app_edge` identifies the four sides
with the corresponding direction edges. These are the edges used to form mates.

## References

* Y. Liu and W. Zheng, *Enhanced six operations and base change theorem for higher
  Artin stacks*, arXiv:1211.5948v4, Proposition 2.2.4 and Remark 2.2.5.
* `CategoryTheory.SimplicialObject.directionEdgeMap` for one direction.
-/

public section

open CategoryTheory Opposite MonoidalCategory
open scoped Simplicial

universe u v

namespace CategoryTheory.SimplicialObject

variable {I : Type u} [DecidableEq I] {i j l d : I}

/-- The degree tuple supported on the two indicated directions. -/
def directionSquareDegree (i j l : I) : SimplexCategoryᵒᵖ :=
  if l = i ∨ l = j then op ⦋1⦌ else op ⦋0⦌

/-- Each active direction has degree one. -/
@[simp]
lemma directionSquareDegree_of_mem (h : l = i ∨ l = j) :
    directionSquareDegree i j l = op ⦋1⦌ := by
  rw [directionSquareDegree, ite_eq_left h]

/-- All other directions have degree zero. -/
@[simp]
lemma directionSquareDegree_of_notMem (h : ¬ (l = i ∨ l = j)) :
    directionSquareDegree i j l = op ⦋0⦌ := by
  rw [directionSquareDegree, ite_eq_right h]

variable {n : SimplexCategoryᵒᵖ}

/-- Apply the specified maps at the two active coordinates and degenerate elsewhere. -/
def directionSquareMap (i j : I) (p : I → (op ⦋1⦌ ⟶ n)) :
    directionSquareDegree i j ⟶ (fun _ => n) := fun l =>
  if h : l = i ∨ l = j then eqToHom (directionSquareDegree_of_mem h) ≫ p l
  else eqToHom (directionSquareDegree_of_notMem h) ≫ (default : n.unop ⟶ ⦋0⦌).op

/-- An active coordinate uses its specified simplex map. -/
@[simp]
lemma directionSquareMap_of_mem (h : l = i ∨ l = j) (p : I → (op ⦋1⦌ ⟶ n)) :
    directionSquareMap i j p l = eqToHom (directionSquareDegree_of_mem h) ≫ p l :=
  by rw [directionSquareMap, dite_eq_left h]

/-- An inactive coordinate uses the unique map to degree zero, in the opposite category. -/
@[simp]
lemma directionSquareMap_of_notMem (h : ¬ (l = i ∨ l = j)) (p : I → (op ⦋1⦌ ⟶ n)) :
    directionSquareMap i j p l =
      eqToHom (directionSquareDegree_of_notMem h) ≫ (default : n.unop ⟶ ⦋0⦌).op :=
  by rw [directionSquareMap, dite_eq_right h]

/-- Postcomposition by a constant tuple acts coordinatewise on the specified maps. -/
@[reassoc (attr := simp)]
lemma directionSquareMap_comp (i j : I) (p : I → (op ⦋1⦌ ⟶ n))
    {m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    directionSquareMap i j p ≫ (fun _ => f) =
      directionSquareMap i j (fun l => p l ≫ f) := by
  apply Pi.ext
  intro l
  rw [Pi.comp_apply]
  by_cases h : l = i ∨ l = j
  · rw [directionSquareMap_of_mem h, directionSquareMap_of_mem h, Category.assoc]
  · rw [directionSquareMap_of_notMem h, directionSquareMap_of_notMem h, Category.assoc]
    congr 1

/-- Retain direction `d` and take face `k` in the other active direction. -/
def directionSquareFace (hd : d = i ∨ d = j) (k : Fin 2) :
    directionSquareDegree i j ⟶ directionDegree d := fun l =>
  if h : l = d then
    eqToHom ((directionSquareDegree_of_mem (i := i) (j := j) (l := l) (h.symm ▸ hd)).trans
      ((congrArg (directionDegree d) h).trans (directionDegree_self d)).symm)
  else if hl : l = i ∨ l = j then
    eqToHom (directionSquareDegree_of_mem hl) ≫ (SimplexCategory.δ k).op ≫
      eqToHom (directionDegree_of_ne h).symm
  else eqToHom ((directionSquareDegree_of_notMem hl).trans (directionDegree_of_ne h).symm)

/-- The retained coordinate stays unchanged. -/
@[simp]
lemma directionSquareFace_self (hd : d = i ∨ d = j) (k : Fin 2) :
    directionSquareFace hd k d =
      eqToHom ((directionSquareDegree_of_mem hd).trans (directionDegree_self d).symm) := by
  rw [directionSquareFace, dite_eq_left rfl]

/-- At the other active coordinate the face is the indicated coface in the opposite category. -/
@[simp]
lemma directionSquareFace_of_mem (hd : d = i ∨ d = j) (k : Fin 2)
    (h : l ≠ d) (hl : l = i ∨ l = j) :
    directionSquareFace hd k l =
      eqToHom (directionSquareDegree_of_mem hl) ≫ (SimplexCategory.δ k).op ≫
        eqToHom (directionDegree_of_ne h).symm := by
  rw [directionSquareFace, dite_eq_right h, dite_eq_left hl]

/-- The face leaves inactive coordinates unchanged. -/
@[simp]
lemma directionSquareFace_of_notMem (hd : d = i ∨ d = j) (k : Fin 2)
    (hl : ¬ (l = i ∨ l = j)) :
    directionSquareFace hd k l =
      eqToHom ((directionSquareDegree_of_notMem hl).trans
        (directionDegree_of_ne (i := d) (j := l) (fun e => hl (e.symm ▸ hd))).symm) := by
  have h : l ≠ d := fun e => hl (e.symm ▸ hd)
  rw [directionSquareFace, dite_eq_right h, dite_eq_right hl]

/-- The edge of a face fixes the other coordinate at the vertex opposite the face index. -/
@[reassoc (attr := simp)]
lemma directionSquareFace_comp_directionEdgeMap (hd : d = i ∨ d = j) (k : Fin 2) :
    directionSquareFace hd k ≫ directionEdgeMap d =
      directionSquareMap i j (fun l => if l = d then 𝟙 _ else
        (SimplexCategory.δ k).op ≫ (SimplexCategory.σ 0).op) := by
  apply Pi.ext
  intro l
  rw [Pi.comp_apply]
  by_cases h : l = d
  · subst l
    rw [directionSquareFace_self, directionEdgeMap_self, directionSquareMap_of_mem hd]
    simp
  rw [directionEdgeMap_of_ne h]
  by_cases hl : l = i ∨ l = j
  · rw [directionSquareFace_of_mem hd k h hl, directionSquareMap_of_mem hl]
    simp [h]
  · rw [directionSquareFace_of_notMem hd k hl, directionSquareMap_of_notMem hl]
    rw [← Category.assoc, eqToHom_trans]
    rw [Subsingleton.elim (SimplexCategory.σ 0) default]

end CategoryTheory.SimplicialObject

namespace CategoryTheory.Functor

open CategoryTheory.SimplicialObject

variable {I : Type u} [DecidableEq I] {i j d : I} {n : SimplexCategoryᵒᵖ}
variable (X : (I → SimplexCategoryᵒᵖ) ⥤ Type v)

/-- The square of the diagonal represented by a simplex in directions `i` and `j`. -/
def directionSquare (i j : I) (x : X.obj (directionSquareDegree i j)) :
    Δ[1] ⊗ Δ[1] ⟶ (multisimplicialDiagonal I (Type v)).obj X where
  app n := ↾fun z => X.map (directionSquareMap i j (n := n) fun l =>
    if l = i then (SSet.stdSimplex.objEquiv z.1).op else (SSet.stdSimplex.objEquiv z.2).op) x
  naturality n m f := by
    rw [multisimplicialDiagonal_obj_map]
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    -- The components land in X on constant tuples. The target of the natural
    -- transformation hides these tuples, so the component application does not rewrite.
    let p (r : SimplexCategoryᵒᵖ) (w : (Δ[1] ⊗ Δ[1] : SSet.{v}).obj r) (l : I) :
        op ⦋1⦌ ⟶ r := if l = i then (SSet.stdSimplex.objEquiv w.1).op else
          (SSet.stdSimplex.objEquiv w.2).op
    -- Only the component application and the diagonal object unfold here.
    change X.map (directionSquareMap i j (p m ((Δ[1] ⊗ Δ[1]).map f z))) x =
      X.map (fun _ : I => f) (X.map (directionSquareMap i j (p n z)) x)
    rw [← Functor.map_comp_apply, directionSquareMap_comp]
    apply congrArg (fun p => X.map (directionSquareMap i j (n := m) p) x)
    funext l
    have proj (a : (Δ[1] : SSet.{v}).obj n) :
        (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{v}).map f a)).op =
          (SSet.stdSimplex.objEquiv a).op ≫ f := by
      rw [SSet.stdSimplex.map_apply, Equiv.apply_symm_apply, op_comp, Quiver.Hom.op_unop]
    by_cases h : l = i
    · simp only [p, ite_eq_left h]
      exact (congrArg (fun a => (SSet.stdSimplex.objEquiv a).op)
        (SSet.prod_map_fst Δ[1] Δ[1] f z)).trans (proj z.1)
    · simp only [p, ite_eq_right h]
      exact (congrArg (fun a => (SSet.stdSimplex.objEquiv a).op)
        (SSet.prod_map_snd Δ[1] Δ[1] f z)).trans (proj z.2)

/-- A simplex of the square acts by the two projections and degeneracies elsewhere. -/
-- Simplify before the product and diagonal object types change.
@[simp↓]
lemma directionSquare_app (x : X.obj (directionSquareDegree i j))
    (z : (Δ[1] ⊗ Δ[1] : SSet.{v}).obj n) :
    (X.directionSquare i j x).app n z =
      X.map (directionSquareMap i j (n := n) fun l =>
        if l = i then (SSet.stdSimplex.objEquiv z.1).op else
          (SSet.stdSimplex.objEquiv z.2).op) x := (rfl)

/-- Retain `d` and fix coordinates different from `d` at the vertex opposite `k`.
For distinct directions this identifies each side with the direction edge of a face. -/
-- Use the side formula before evaluating an arbitrary simplex.
@[simp↓ high]
lemma directionSquare_app_edge (hd : d = i ∨ d = j) (k : Fin 2)
    (x : X.obj (directionSquareDegree i j)) :
    (X.directionSquare i j x).app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (if i = d then 𝟙 ⦋1⦌ else
        SimplexCategory.σ 0 ≫ SimplexCategory.δ k),
       SSet.stdSimplex.objEquiv.symm (if j = d then 𝟙 ⦋1⦌ else
        SimplexCategory.σ 0 ≫ SimplexCategory.δ k)) =
      X.map (directionEdgeMap d) (X.map (directionSquareFace hd k) x) := by
  rw [directionSquare_app, ← Functor.map_comp_apply, directionSquareFace_comp_directionEdgeMap]
  apply congrArg (fun f => X.map f x)
  apply Pi.ext
  intro l
  by_cases hl : l = i ∨ l = j
  · rw [directionSquareMap_of_mem hl, directionSquareMap_of_mem hl]
    by_cases hi : l = i
    · subst l
      by_cases h : i = d <;> simp [h, op_comp]
    · rw [ite_eq_right hi]
      have hj := hl.resolve_left hi
      subst l
      by_cases h : j = d <;> simp [h, op_comp]
  · rw [directionSquareMap_of_notMem hl, directionSquareMap_of_notMem hl]

end CategoryTheory.Functor
