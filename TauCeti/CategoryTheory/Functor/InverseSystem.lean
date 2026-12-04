/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Transitions of inverse systems

An inverse system indexed by a preorder `ι` is a functor `F : ιᵒᵖ ⥤ C`; for `i ≤ j` its transition
is `F.map (homOfLE h).op : F.obj (op j) ⟶ F.obj (op i)`. Towers are the case `ι = ℕ`. This file
records two facts used to manipulate transitions without unfolding the index category: composite
transitions compose, and the transitions out of two equal terms of a product agree, which absorbs
index arithmetic such as `n + 1 + k = n + (k + 1)`. For towers, it also records that composite
transitions of a tower with epimorphic transitions are epimorphisms, and that composite transitions
of a tower whose transitions are eventually isomorphisms are eventually isomorphisms.

## Main declarations

* `CategoryTheory.Functor.map_homOfLE_op_comp_map_homOfLE_op`: transitions compose.
* `CategoryTheory.Functor.π_comp_map_homOfLE_op_congr`: a projection from the product of the
  terms followed by a transition depends only on the index of the projection, not on how it is
  written.
* `CategoryTheory.Functor.epi_map_homOfLE_op`: the composite transitions of a tower with
  epimorphic transitions are epimorphisms.
* `CategoryTheory.Functor.isIso_map_homOfLE_op_of_le`: if the transitions of a tower are
  isomorphisms from index `N` on, so are its composite transitions starting at or above `N`.
-/

public section

namespace CategoryTheory

open Limits Opposite

namespace Functor

variable {C : Type*} [Category* C] {ι : Type*} [Preorder ι] (F : ιᵒᵖ ⥤ C)

/-- The transitions of an inverse system compose: for `i ≤ j ≤ k`, the transition
`F k ⟶ F j` followed by `F j ⟶ F i` is the transition `F k ⟶ F i`. -/
@[reassoc]
lemma map_homOfLE_op_comp_map_homOfLE_op {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) :
    F.map (homOfLE hjk).op ≫ F.map (homOfLE hij).op = F.map (homOfLE (hij.trans hjk)).op := by
  rw [← F.map_comp, ← op_comp, homOfLE_comp]

/-- Projections from the product of the terms of an inverse system to two equal terms, followed by
the transitions to a fixed term, agree. This absorbs index arithmetic such as
`n + 1 + k = n + (k + 1)`, which does not hold definitionally. -/
lemma π_comp_map_homOfLE_op_congr [HasProduct fun i : ι ↦ F.obj (op i)] {n i j : ι} (h : i = j)
    (hi : n ≤ i) (hj : n ≤ j) :
    Pi.π (fun i : ι ↦ F.obj (op i)) i ≫ F.map (homOfLE hi).op =
      Pi.π (fun i : ι ↦ F.obj (op i)) j ≫ F.map (homOfLE hj).op := by
  subst h
  rfl

/-- The composite transitions of a tower with epimorphic transitions are epimorphisms. -/
lemma epi_map_homOfLE_op {F : ℕᵒᵖ ⥤ C} (hF : ∀ n, Epi (F.map (homOfLE (Nat.le_succ n)).op))
    {n k : ℕ} (h : n ≤ k) : Epi (F.map (homOfLE h).op) := by
  induction k, h using Nat.le_induction with
  | base => simpa using (inferInstance : Epi (𝟙 (F.obj (op n))))
  | succ k hnk ih =>
    rw [← F.map_homOfLE_op_comp_map_homOfLE_op hnk (Nat.le_succ k)]
    have := hF k
    exact epi_comp _ _

/-- If the transitions `F (n + 1) ⟶ F n` of a tower are isomorphisms for `n ≥ N`, then so are the
composite transitions `F k ⟶ F m` for `N ≤ m ≤ k`. -/
lemma isIso_map_homOfLE_op_of_le {F : ℕᵒᵖ ⥤ C} {N : ℕ}
    (hF : ∀ n, N ≤ n → IsIso (F.map (homOfLE (Nat.le_succ n)).op)) {m k : ℕ} (hm : N ≤ m)
    (h : m ≤ k) : IsIso (F.map (homOfLE h).op) := by
  induction k, h using Nat.le_induction with
  | base => simpa using (inferInstance : IsIso (𝟙 (F.obj (op m))))
  | succ k hmk ih =>
    rw [← F.map_homOfLE_op_comp_map_homOfLE_op hmk (Nat.le_succ k)]
    have := hF k (hm.trans hmk)
    infer_instance

end Functor

end CategoryTheory
