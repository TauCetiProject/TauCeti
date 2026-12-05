/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.LinearAlgebra.Matrix.Determinant.SparseRowCol

/-!
# The characteristic polynomial of a graph with an isolated or a pendant vertex

Write `p_G = det(t I - A)` for the characteristic polynomial of the adjacency matrix `A` of a
finite simple graph `G`, over a commutative ring. If `v` is an isolated vertex, the column of `A`
at `v` vanishes, and the characteristic polynomial factors as `t` times that of the graph
`G - v` induced on the other vertices: `p_G = t p_{G - v}`. On a single vertex this reads
`p_{K₁} = t`, the characteristic polynomial of the empty graph being `1`. If `v` is a pendant
vertex, of degree `1` with neighbour `u`, then `p_G = t p_{G - v} - p_{G - u - v}`.

## Main results

* `SimpleGraph.charpoly_adjMatrix_of_degree_eq_zero`: if `v` has degree `0`, then
  `p_G = t p_{G - v}`.
* `SimpleGraph.charpoly_adjMatrix_of_leaf`: if `v` has degree `1` and neighbour `u`, then
  `p_G = t p_{G - v} - p_{G - u - v}`.

## References

* D. Cvetkovic, P. Rowlinson, S. Simic, *An Introduction to the Theory of Graph Spectra*,
  Cambridge University Press (2010), Section 2.3, and Theorem 2.2.1, p. 30.
* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press (1993), Additional
  result 2a, p. 11.

The statement over `ℤ` and a proof through Mathlib's `Matrix.twoBlockTriangular_det` are in
lean-ASGT, `ASGT/GraphPolynomials/Characteristic.lean` (`charpoly_adjMatrix_of_degree_eq_zero`);
the proof here goes through Tau Ceti's
`Matrix.charpoly_eq_X_sub_C_mul_charpoly_toBlock`. The pendant-vertex recurrence is adapted from
`charpoly_adjMatrix_of_leaf` in the same lean-ASGT file (https://github.com/bjbraams/lean-ASGT),
stated there over `ℤ`.
-/

public section

open Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **The characteristic polynomial at an isolated vertex.** If the vertex `v` has degree `0`,
the characteristic polynomial of the adjacency matrix of `G` over a commutative ring is `X` times
that of the graph induced on the other vertices. -/
theorem charpoly_adjMatrix_of_degree_eq_zero (R : Type*) [CommRing R] {v : V}
    (hv : G.degree v = 0) :
    (G.adjMatrix R).charpoly = X * ((G.induce ({v}ᶜ : Set V)).adjMatrix R).charpoly := by
  have hcol (w : V) (_ : w ≠ v) : G.adjMatrix R w v = 0 := by
    simp [adjMatrix_apply, G.adj_comm w v, (G.degree_eq_zero v).1 hv w]
  let e : {w // w ≠ v} ≃ ({v}ᶜ : Set V) :=
    Equiv.subtypeEquivRight fun _ ↦ Set.mem_compl_singleton_iff.symm
  -- The block of `A` off `v`, reindexed by `e`, is the adjacency matrix of the induced graph.
  have hblock : reindex e e ((G.adjMatrix R).toBlock (· ≠ v) (· ≠ v)) =
      (G.induce ({v}ᶜ : Set V)).adjMatrix R := by
    ext i j
    simp [e, reindex_apply, adjMatrix_apply]
  rw [charpoly_eq_X_sub_C_mul_charpoly_toBlock hcol, ← charpoly_reindex e, hblock]
  simp [adjMatrix_apply]

/-- An enumeration of the vertices of `G` by `Fin (k + 2)`, with `v` at `0`, `u` at `1` and the
graph induced on `{u, v}ᶜ` enumerated by the remaining indices. -/
private theorem exists_equiv_fin_leaf {u v : V} (huv : u ≠ v) :
    ∃ e : Fin (Fintype.card ({u, v}ᶜ : Set V) + 2) ≃ V, e 0 = v ∧ e 1 = u ∧
      ∃ eU : Fin (Fintype.card ({u, v}ᶜ : Set V) + 1) ≃ ({v}ᶜ : Set V),
        (∀ i, e i.succ = eU i) ∧
          ∀ i, e i.succ.succ = ((Fintype.equivFin ({u, v}ᶜ : Set V)).symm i : V) := by
  let S := ({u, v}ᶜ : Set V)
  let U := ({v}ᶜ : Set V)
  let u' : U := ⟨u, huv⟩
  let eS : S ≃ {x : U // x ≠ u'} :=
    { toFun x := ⟨⟨x.val, fun h ↦ x.property (Set.mem_insert_of_mem u h)⟩,
        fun h ↦ x.property (Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val h)))⟩
      invFun x := ⟨x.val.val, fun h ↦ (Set.mem_insert_iff.mp h).elim
        (fun he ↦ x.property (Subtype.ext he)) (fun he ↦ x.val.property he)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let eU : Fin (Fintype.card S + 1) ≃ U := (finSuccEquiv _).trans
    ((Equiv.optionCongr ((Fintype.equivFin S).symm.trans eS)).trans (Equiv.optionSubtypeNe u'))
  let e : Fin (Fintype.card S + 2) ≃ V := (finSuccEquiv _).trans
    ((Equiv.optionCongr (eU.trans (Equiv.subtypeEquivRight fun _ ↦
      Set.mem_compl_singleton_iff))).trans (Equiv.optionSubtypeNe v))
  have hU (i : Fin (Fintype.card S + 1)) : e i.succ = eU i := by
    simp [e, finSuccEquiv_succ]
  refine ⟨e, by simp [e, finSuccEquiv_zero], ?_, eU, hU, fun i ↦ ?_⟩
  · rw [← Fin.succ_zero_eq_one, hU]
    simp only [eU, Equiv.trans_apply, finSuccEquiv_zero, Equiv.optionCongr_apply, Option.map_none,
      Equiv.optionSubtypeNe_none, u']
  · rw [hU]
    simp only [eU, Equiv.trans_apply, finSuccEquiv_succ, Equiv.optionCongr_apply, Option.map_some,
      Equiv.optionSubtypeNe_some, eS, Equiv.coe_fn_mk, S]

/-- **The characteristic polynomial at a pendant vertex.** If `v` has degree `1` and neighbour
`u`, the characteristic polynomial of the adjacency matrix of `G` over a commutative ring is
`p_G = X p_{G - v} - p_{G - u - v}`, where `G - v` and `G - u - v` are the graphs induced on
`{v}ᶜ` and `{u, v}ᶜ`. -/
theorem charpoly_adjMatrix_of_leaf (R : Type*) [CommRing R] {u v : V} (huv : G.Adj u v)
    (hv : G.degree v = 1) :
    (G.adjMatrix R).charpoly =
      X * ((G.induce ({v}ᶜ : Set V)).adjMatrix R).charpoly -
        ((G.induce ({u, v}ᶜ : Set V)).adjMatrix R).charpoly := by
  obtain ⟨e, h0, h1, eU, hU, hS⟩ := exists_equiv_fin_leaf huv.ne
  obtain ⟨w, -, hw⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
  have hx (i : Fin (Fintype.card ({u, v}ᶜ : Set V))) : ¬G.Adj v (e i.succ.succ) := fun h ↦ by
    have := congrArg Fin.val (e.injective ((hw _ h).trans ((hw _ huv.symm).symm.trans h1.symm)))
    simp at this
  -- The characteristic matrix in the enumeration `e`.
  set A := (G.adjMatrix R).charmatrix.submatrix e e with hA
  have hminor (s : Set V) [Fintype s] [DecidableRel (G.induce s).Adj] :
      (G.adjMatrix R).charmatrix.submatrix (Subtype.val : s → V) Subtype.val =
        ((G.induce s).adjMatrix R).charmatrix := by
    rw [← charmatrix_submatrix _ Subtype.val_injective]
    exact congrArg charmatrix ((Embedding.induce s).submatrix_adjMatrix R)
  have hne (i : Fin (Fintype.card ({u, v}ᶜ : Set V))) : v ≠ e i.succ.succ :=
    fun h ↦ Fin.succ_ne_zero i.succ (e.injective (h0.trans h)).symm
  have hrow (i : Fin (Fintype.card ({u, v}ᶜ : Set V))) : A 0 i.succ.succ = 0 := by
    rw [hA, submatrix_apply, h0, charmatrix_apply_ne _ _ _ (hne i), adjMatrix_apply,
      ite_eq_right (hx i), C_0, neg_zero]
  have hcol (i : Fin (Fintype.card ({u, v}ᶜ : Set V))) : A i.succ.succ 0 = 0 := by
    rw [hA, submatrix_apply, h0, charmatrix_apply_ne _ _ _ (hne i).symm, adjMatrix_apply,
      ite_eq_right fun h ↦ hx i h.symm, C_0, neg_zero]
  have h₁ : A.submatrix Fin.succ Fin.succ =
      ((G.induce ({v}ᶜ : Set V)).adjMatrix R).charmatrix.submatrix eU eU := by
    rw [← hminor]
    ext i j : 1
    simp [hA, hU]
  have h₂ : A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) =
      ((G.induce ({u, v}ᶜ : Set V)).adjMatrix R).charmatrix.submatrix
        (Fintype.equivFin _).symm (Fintype.equivFin _).symm := by
    rw [← hminor]
    ext i j : 1
    simp [hA, hS]
  rw [charpoly, ← det_submatrix_equiv_self e, ← hA, det_eq_sub_of_sparse_row_col A hrow hcol, h₁,
    h₂, det_submatrix_equiv_self, det_submatrix_equiv_self]
  simp [hA, h0, h1, charmatrix_apply_eq, charmatrix_apply_ne _ _ _ huv.ne,
    charmatrix_apply_ne _ _ _ huv.ne.symm, adjMatrix_apply, huv, huv.symm, charpoly]

end SimpleGraph
