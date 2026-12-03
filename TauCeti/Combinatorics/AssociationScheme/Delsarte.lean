/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Combinatorics.AssociationScheme.Basic

/-!
# Class graphs and Frobenius projection for Delsarte theory

The graph `TauCeti.classGraph` uses `SimpleGraph.fromRel` to join distinct points of a
symmetric class function when their class is selected. Its independent sets are characterized
by `TauCeti.classGraph_isIndepSet_iff`.

Using the adjacency matrices and valencies from `AssociationScheme.Basic` and the
inner product from `Matrix.frobeniusInnerProductSpace`,
`TauCeti.starProjection_bmAlgebra_eq_sum` computes the Frobenius orthogonal
projection onto `bmAlgebra`.
-/

public section

noncomputable section

open Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

namespace TauCeti

variable {X : Type*} {d : ℕ}

/-- The class graph of `rel` with selected classes `R`. It joins distinct points
whose class in at least one direction belongs to `R`. For an association scheme
this is independent of the direction, and the diagonal class contributes no edges. -/
def classGraph {C : Type*} (rel : X → X → C) (R : Finset C) : SimpleGraph X :=
  SimpleGraph.fromRel fun x y ↦ rel x y ∈ R

/-- Adjacency in `classGraph rel R` requires distinct points and a selected class
in at least one direction, whether or not `rel` is symmetric. -/
@[simp low]
theorem classGraph_adj_iff {C : Type*} (rel : X → X → C) (R : Finset C) (x y : X) :
    (classGraph rel R).Adj x y ↔ x ≠ y ∧ (rel x y ∈ R ∨ rel y x ∈ R) :=
  SimpleGraph.fromRel_adj _ x y

/-- If membership of `rel x y` in `R` is symmetric, adjacency in `classGraph rel R`
is exactly being distinct and having class in `R`. -/
@[simp]
theorem classGraph_adj {C : Type*} (rel : X → X → C) (R : Finset C)
    (hsymm : Std.Symm (fun x y ↦ rel x y ∈ R)) (x y : X) :
    (classGraph rel R).Adj x y ↔ x ≠ y ∧ rel x y ∈ R := by
  have hmem : rel y x ∈ R → rel x y ∈ R := hsymm.symm y x
  simp only [classGraph_adj_iff, or_iff_left_of_imp hmem]

/-- A set `S` is independent in `classGraph rel R` exactly when no distinct pair
of points of `S` has class in `R`. -/
@[simp]
theorem classGraph_isIndepSet_iff {C : Type*} (rel : X → X → C) (R : Finset C)
    (S : Set X) :
    (classGraph rel R).IsIndepSet S ↔ S.Pairwise (fun x y ↦ rel x y ∉ R) := by
  simp only [SimpleGraph.isIndepSet_iff, classGraph_adj_iff]
  constructor
  · intro h x hx y hy hne hmem
    exact h hx hy hne ⟨hne, Or.inl hmem⟩
  · intro h x hx y hy hne hadj
    exact hadj.2.elim (h hx hy hne) (h hy hx hne.symm)

variable [Fintype X]

/-- The Frobenius inner products of `adjMat` are zero across distinct classes and equal to
`|X|` times the valency on the diagonal. -/
theorem inner_adjMat_adjMat (rel : X → X → Fin (d + 1)) (i j : Fin (d + 1)) :
    ⟪adjMat rel i, adjMat rel j⟫ =
      if i = j then (Fintype.card X : ℝ) * valency rel i else 0 := by
  classical
  rw [Matrix.frobenius_real_inner_eq_sum_mul,
    ← Fintype.sum_prod_type (fun p : X × X ↦ adjMat rel i p.1 p.2 * adjMat rel j p.1 p.2)]
  obtain rfl | hij := eq_or_ne i j
  · simp only [card_mul_valency, adjMat_apply, ite_zero_mul_ite_zero, and_self, mul_one,
      sum_boole, ite_true]
  · rw [ite_eq_right hij]
    refine sum_eq_zero fun p _ ↦ ?_
    simp only [adjMat_apply, ite_zero_mul_ite_zero]
    exact ite_eq_right fun h ↦ hij (h.1.symm.trans h.2)

/-- The Frobenius projection onto `bmAlgebra rel` in adjacency coordinates
(Godsil, *Association Schemes*, Theorem 3.2.1). This formula also holds for a class function
with empty classes, whose adjacency matrices vanish. -/
theorem starProjection_bmAlgebra_eq_sum (rel : X → X → Fin (d + 1))
    (M : Matrix X X ℝ) :
    (bmAlgebra rel).starProjection M =
      ∑ i, (⟪adjMat rel i, M⟫ / ((Fintype.card X : ℝ) * valency rel i)) • adjMat rel i := by
  classical
  let c (i : Fin (d + 1)) : ℝ :=
    ⟪adjMat rel i, M⟫ / ((Fintype.card X : ℝ) * valency rel i)
  have hc (i : Fin (d + 1)) :
      ⟪M, adjMat rel i⟫ = c i * ((Fintype.card X : ℝ) * valency rel i) := by
    by_cases h : (Fintype.card X : ℝ) * valency rel i = 0
    · have hi : adjMat rel i = 0 := inner_self_eq_zero.mp
        ((inner_adjMat_adjMat rel i i).trans ((ite_eq_left rfl).trans h))
      rw [hi, inner_zero_right, h, mul_zero]
    · rw [real_inner_comm (adjMat rel i) M]
      exact (div_mul_cancel₀ _ h).symm
  let P := ∑ j, c j • adjMat rel j
  have hgen (i : Fin (d + 1)) : ⟪M - P, adjMat rel i⟫ = 0 := by
    simp only [P, inner_sub_left, sum_inner, real_inner_smul_left, inner_adjMat_adjMat,
      mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, hc, sub_self]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (v := P) ?_ ?_
  · exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (adjMat_mem_bmAlgebra rel i)
  · intro N hN
    obtain ⟨a, rfl⟩ := (mem_bmAlgebra_iff_exists_sum rel).mp hN
    simp only [inner_sum, real_inner_smul_right, hgen, mul_zero, sum_const_zero]

end TauCeti
