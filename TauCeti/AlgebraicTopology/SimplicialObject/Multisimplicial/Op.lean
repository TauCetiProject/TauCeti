/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Rev
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Whiskering

/-!
# Reversal of selected simplicial directions

For any type of directions, a subset with decidable membership and any target category,
`multisimplicialOp` reverses the chosen directions by precomposition. The degree tuple
is unchanged, so in particular the vertices are unchanged. The theorem
`multisimplicialOp_comp_self` gives the involution law.

## References

* Y. Liu and W. Zheng, *Enhanced six operations and base change theorem for higher
  Artin stacks*, arXiv:1211.5948v4, Proposition 2.2.4 and Remark 2.2.5.
* Mathlib's `SimplexCategory.rev` and `SimplicialObject.opFunctor` for one direction.
-/

@[expose] public section

open CategoryTheory Opposite

namespace CategoryTheory.SimplicialObject

variable {I : Type*} (J : Set I) [DecidablePred (· ∈ J)]

/-- Reverse the simplex maps in the directions in `J`. -/
def multisimplicialRev : (I → SimplexCategoryᵒᵖ) ⥤ (I → SimplexCategoryᵒᵖ) :=
  Functor.pi fun i => {
    obj := id
    map := fun f => if i ∈ J then (SimplexCategory.rev.map f.unop).op else f
    map_id := by
      intro n
      by_cases hi : i ∈ J <;> simp [hi]
    map_comp := by
      intro n m k f g
      by_cases hi : i ∈ J <;> simp [hi] }

/-- Reversal fixes the degree tuple. -/
@[simp] lemma multisimplicialRev_obj (n : I → SimplexCategoryᵒᵖ) :
    (multisimplicialRev J).obj n = n := by
  rfl

/-- The component at `i` is reversed exactly when `i` belongs to `J`. -/
@[simp] lemma multisimplicialRev_map_apply {n m : I → SimplexCategoryᵒᵖ} (f : n ⟶ m) (i : I) :
    ((multisimplicialRev J).map f) i =
      if i ∈ J then (SimplexCategory.rev.map (f i).unop).op else f i := by
  rfl

/-- Reversing the same directions twice fixes the indexing category. -/
@[simp] lemma multisimplicialRev_comp_self :
    multisimplicialRev J ⋙ multisimplicialRev J = 𝟭 _ := by
  refine Functor.ext (fun _ => rfl) ?_
  intro n m f
  have h : (multisimplicialRev J).map ((multisimplicialRev J).map f) = f := by
    apply Pi.ext
    intro i
    -- State the two coordinate actions at the original degree to avoid transports.
    let reverse (g : n i ⟶ m i) := if i ∈ J then (SimplexCategory.rev.map g.unop).op else g
    have involution : reverse (reverse (f i)) = f i := by
      by_cases hi : i ∈ J <;> simp [reverse, hi]
    exact involution
  -- The object function is definitionally the identity, so both transports are identities.
  exact h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (C : Type*) [Category* C]

/-- Precompose a multisimplicial object with reversal in the directions in `J`. -/
@[simps!]
def multisimplicialOp : ((I → SimplexCategoryᵒᵖ) ⥤ C) ⥤ ((I → SimplexCategoryᵒᵖ) ⥤ C) :=
  (Functor.whiskeringLeft _ _ C).obj (multisimplicialRev J)

/-- Reversing the same directions twice gives the identity functor on diagrams. -/
@[simp] lemma multisimplicialOp_comp_self :
    multisimplicialOp J C ⋙ multisimplicialOp J C = 𝟭 _ := by
  rw [multisimplicialOp, ← Functor.whiskeringLeft_obj_comp, multisimplicialRev_comp_self,
    Functor.whiskeringLeft_obj_id]

end CategoryTheory.SimplicialObject
