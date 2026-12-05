/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Basic
public import TauCeti.Combinatorics.SimpleGraph.Clique.Basic

/-!
# Class graphs of association schemes

`TauCeti.classGraph` uses `SimpleGraph.fromRel` to join distinct points whose class
in at least one direction is selected. By `TauCeti.classGraph_isIndepSet_iff`,
independent sets avoid selected classes on distinct pairs.
For a symmetric association scheme, `TauCeti.IsAssocScheme.classGraph_adj` gives
the one-direction adjacency test, and `TauCeti.IsAssocScheme.classGraph_sdiff_zero`
shows that deleting the diagonal class from the selection does not change the graph.
-/

public section

namespace TauCeti

variable {X C : Type*}

/-- The class graph of `rel` with selected classes `R` joins distinct points
whose class in at least one direction belongs to `R`. -/
def classGraph (rel : X → X → C) (R : Set C) : SimpleGraph X :=
  SimpleGraph.fromRel fun x y ↦ rel x y ∈ R

/-- Adjacency in `classGraph rel R` requires distinct points and a selected class
in at least one direction. -/
@[simp low]
theorem classGraph_adj (rel : X → X → C) (R : Set C) (x y : X) :
    (classGraph rel R).Adj x y ↔ x ≠ y ∧ (rel x y ∈ R ∨ rel y x ∈ R) :=
  SimpleGraph.fromRel_adj _ x y

/-- If membership of `rel x y` in `R` is symmetric, adjacency in `classGraph rel R`
is exactly being distinct and having class in `R`. -/
@[simp]
theorem classGraph_adj_of_symm (rel : X → X → C) (R : Set C)
    (hsymm : Std.Symm (fun x y ↦ rel x y ∈ R)) (x y : X) :
    (classGraph rel R).Adj x y ↔ x ≠ y ∧ rel x y ∈ R := by
  have hmem : rel y x ∈ R → rel x y ∈ R := hsymm.symm y x
  simp only [classGraph_adj, or_iff_left_of_imp hmem]

/-- A set `S` is independent in `classGraph rel R` exactly when no distinct pair
of points of `S` has class in `R`. -/
@[simp]
theorem classGraph_isIndepSet_iff (rel : X → X → C) (R : Set C) (S : Set X) :
    (classGraph rel R).IsIndepSet S ↔ S.Pairwise (fun x y ↦ rel x y ∉ R) :=
  SimpleGraph.isIndepSet_fromRel_iff _ S

/-- Removing a class `c` from the selection does not change the class graph if
`c` never occurs on a pair of distinct points. -/
theorem classGraph_sdiff_singleton_of_ne (rel : X → X → C) (R : Set C) {c : C}
    (hc : ∀ ⦃x y⦄, x ≠ y → rel x y ≠ c) :
    classGraph rel (R \ {c}) = classGraph rel R := by
  ext x y
  simp only [classGraph_adj, Set.mem_sdiff, Set.mem_singleton_iff]
  refine and_congr_right fun hxy ↦ ?_
  simp only [hc hxy, hc hxy.symm, not_false_eq_true, and_true]

variable [Fintype X] {d : ℕ} {rel : X → X → Fin (d + 1)}

/-- In a symmetric association scheme, distinct points are adjacent in
`classGraph rel R` precisely when their class belongs to `R`. -/
@[simp high]
theorem IsAssocScheme.classGraph_adj (h : IsAssocScheme rel) (R : Set (Fin (d + 1))) (x y : X) :
    (classGraph rel R).Adj x y ↔ x ≠ y ∧ rel x y ∈ R :=
  classGraph_adj_of_symm rel R ⟨fun x y hxy ↦ (h.rel_comm x y) ▸ hxy⟩ x y

/-- In an association scheme, removing the diagonal class `0` from the selection
does not change the class graph, because adjacency requires distinct points. -/
@[simp]
theorem IsAssocScheme.classGraph_sdiff_zero (h : IsAssocScheme rel) (R : Set (Fin (d + 1))) :
    classGraph rel (R \ {0}) = classGraph rel R :=
  classGraph_sdiff_singleton_of_ne rel R fun _ _ hxy heq ↦ hxy ((h.rel_eq_zero_iff _ _).1 heq)

end TauCeti
