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
`multisimplicialOp_comp_self` gives the involution law. Reversing no directions gives the identity.
When a diagram of categories admits partial adjoints along the directions in `J`,
taking those adjoints reverses the selected edges. The resulting diagram is indexed
by `X^{op_J}`, the reversal constructed here.

## References

* Y. Liu and W. Zheng, *Enhanced six operations and base change theorem for higher
  Artin stacks*, arXiv:1211.5948v4, Proposition 2.2.4 and Remark 2.2.5.
  These results use `X^{op_J}` for partial left and right adjoints, respectively.
  This file proves the reversal laws only.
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

/-- Reversing the same directions twice fixes each simplex map. -/
@[simp] lemma multisimplicialRev_map_map {n m : I → SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    (multisimplicialRev J).map ((multisimplicialRev J).map f) = f := by
  apply Pi.ext
  intro i
  -- State the two coordinate actions at the original degree to avoid transports.
  let reverse (g : n i ⟶ m i) := if i ∈ J then (SimplexCategory.rev.map g.unop).op else g
  have involution : reverse (reverse (f i)) = f i := by
    by_cases hi : i ∈ J <;> simp [reverse, hi]
  exact involution

/-- Reversing the same directions twice fixes the indexing category. -/
@[simp] lemma multisimplicialRev_comp_self :
    multisimplicialRev J ⋙ multisimplicialRev J = 𝟭 _ := by
  refine Functor.ext (fun _ => rfl) ?_
  intro n m f
  -- The object function is definitionally the identity, so both transports are identities.
  exact (multisimplicialRev_map_map J f).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Reversing no directions fixes the indexing category. -/
@[simp] lemma multisimplicialRev_empty [DecidablePred (· ∈ (∅ : Set I))] :
    multisimplicialRev (∅ : Set I) = 𝟭 _ := by
  refine Functor.ext (fun _ => rfl) ?_
  intro n m f
  have h : (multisimplicialRev (∅ : Set I)).map f = f := by
    apply Pi.ext
    intro i
    simp only [multisimplicialRev_map_apply, Set.notMem_empty, ite_false]
    exact Eq.refl (f i)
  -- The degree tuple is definitionally unchanged.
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

/-- Reversing the same directions twice fixes each multisimplicial object. -/
@[simp] lemma multisimplicialOp_obj_obj_self (X : (I → SimplexCategoryᵒᵖ) ⥤ C) :
    (multisimplicialOp J C).obj ((multisimplicialOp J C).obj X) = X :=
  Functor.congr_obj (multisimplicialOp_comp_self J C) X

/-- Reversing no directions fixes the functor on diagrams. -/
@[simp] lemma multisimplicialOp_empty [DecidablePred (· ∈ (∅ : Set I))] :
    multisimplicialOp (∅ : Set I) C = 𝟭 _ := by
  rw [multisimplicialOp, multisimplicialRev_empty, Functor.whiskeringLeft_obj_id]

end CategoryTheory.SimplicialObject
