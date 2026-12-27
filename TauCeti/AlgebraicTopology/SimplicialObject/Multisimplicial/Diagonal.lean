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
diagram to the constant degree tuples. For a chosen direction with decidable equality on
the directions, `directionDegeneracy` inserts degeneracies in all other coordinates.
The lemma `directionDegeneracy_comp_multisimplicialDiagonal_δ` computes both faces of
the resulting diagonal edge by taking the corresponding face in the chosen direction.

## References

* Y. Liu and W. Zheng, *Enhanced six operations and base change theorem for higher
  Artin stacks*, arXiv:1211.5948v4, Proposition 2.2.4 and Remark 2.2.5.
* `CategoryTheory.SimplicialObject.diag` for the bisimplicial case.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v w

namespace CategoryTheory.SimplicialObject

variable (I : Type u) (C : Type v) [Category.{w} C]

/-- Restriction to the constant tuples of simplex degrees and simplex maps. -/
-- The composite with the direction degeneracy needs the diagonal object in degree one.
@[expose, simps!]
def multisimplicialDiagonal : ((I → SimplexCategoryᵒᵖ) ⥤ C) ⥤ SimplicialObject C :=
  (Functor.whiskeringLeft _ _ C).obj (Functor.pi' fun _ : I => 𝟭 SimplexCategoryᵒᵖ)

variable {I C} [DecidableEq I]

/-- The degree tuple with degree one at `i` and zero elsewhere. -/
def directionDegree (i : I) (j : I) : SimplexCategoryᵒᵖ :=
  op ⦋(decide (j = i)).toNat⦌

/-- The identity at `i` and the unique degeneracy from degree zero elsewhere. -/
def directionDegeneracy (i : I) : directionDegree i ⟶ (fun _ => op ⦋1⦌) := fun j =>
  Bool.rec (motive := fun b => op ⦋b.toNat⦌ ⟶ op ⦋1⦌)
    (SimplexCategory.σ 0).op (𝟙 _) (decide (j = i))

/-- The face indexed by `k` in direction `i` and the identity elsewhere. -/
def directionFace (i : I) (k : Fin 2) : directionDegree i ⟶ (fun _ => op ⦋0⦌) := fun j =>
  Bool.rec (motive := fun b => op ⦋b.toNat⦌ ⟶ op ⦋0⦌)
    (𝟙 _) (SimplexCategory.δ k).op (decide (j = i))

/-- Both faces of a diagonal edge obtained from direction `i` agree with the corresponding
faces in direction `i`. -/
@[reassoc, simp]
lemma directionDegeneracy_comp_multisimplicialDiagonal_δ
    (X : (I → SimplexCategoryᵒᵖ) ⥤ C) (i : I) (k : Fin 2) :
    X.map (directionDegeneracy i) ≫ ((multisimplicialDiagonal I C).obj X).δ k =
      X.map (directionFace i k) := by
  rw [δ_def, multisimplicialDiagonal_obj_map]
  dsimp only [Functor.pi', Functor.id]
  refine (X.map_comp (directionDegeneracy i) (fun _ => (SimplexCategory.δ k).op)).symm.trans ?_
  apply congrArg X.map
  apply Pi.ext
  intro j
  rw [Pi.comp_apply]
  dsimp only [directionDegeneracy, directionFace, directionDegree]
  generalize decide (j = i) = b
  cases b
  · fin_cases k
    · exact congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ => f.op) (SimplexCategory.δ_comp_σ_self (i := 0))
    · exact congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ => f.op) (SimplexCategory.δ_comp_σ_succ (i := 0))
  · exact Category.id_comp _

end CategoryTheory.SimplicialObject

