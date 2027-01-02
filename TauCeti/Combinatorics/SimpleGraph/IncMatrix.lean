/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.IncMatrix

/-!
# The unsigned incidence matrix of a graph

Mathlib's `SimpleGraph.incMatrix` has a column for each element of `Sym2 V`, and the columns
outside the edges of `G` are zero. The unsigned incidence matrix keeps only the columns at the
edges: it is the vertex-edge matrix `U` with `U_{x e} = 1` when `x ∈ e` and `0` otherwise.

## Main definitions

* `SimpleGraph.unsignedIncMatrix`: the vertex-edge incidence matrix with columns indexed by the
  edges.

## Main results

* `SimpleGraph.unsignedIncMatrix_apply`: `U_{x e} = 1` when `x ∈ e` and `0` otherwise.
* `SimpleGraph.unsignedIncMatrix_apply_eq_zero_iff`,
  `SimpleGraph.unsignedIncMatrix_apply_eq_one_iff`: when `1 ≠ 0`, `U_{x e} = 0` exactly when
  `x ∉ e`, and `U_{x e} = 1` exactly when `x ∈ e`.
* `SimpleGraph.unsignedIncMatrix_mul_transpose_eq_incMatrix_mul_transpose`: `U Uᵀ` is the
  product of `incMatrix` with its transpose.
* `SimpleGraph.incMatrix_apply_nonneg`: the entries of `incMatrix` are nonnegative.
* `SimpleGraph.Adj.col_incMatrix_mk`, `SimpleGraph.col_incMatrix_of_notMem_edgeSet`: the column of
  `incMatrix` at an edge is `1` at its two ends, and the columns outside the edges are zero.
* `SimpleGraph.unsignedIncMatrix_map`: the unsigned incidence matrix is preserved by every map
  sending `0` to `0` and `1` to `1`.
* `SimpleGraph.unsignedIncMatrix_mulVec`: `U x` is the vector of the sums of `x` over the edges
  at each vertex.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The entries of the incidence matrix are nonnegative. -/
theorem incMatrix_apply_nonneg {R : Type*} [Zero R] [One R] [Preorder R] [ZeroLEOneClass R]
    (x : V) (e : Sym2 V) : 0 ≤ G.incMatrix R x e := by
  rw [incMatrix_apply']
  split_ifs
  exacts [zero_le_one, le_rfl]

variable {G} in
/-- The column of the incidence matrix at an edge has the entry `1` at its two ends. -/
theorem Adj.col_incMatrix_mk {R : Type*} [AddZeroClass R] [One R] {x y : V} (h : G.Adj x y) :
    (G.incMatrix R).col s(x, y) = Pi.single x 1 + Pi.single y 1 := by
  ext v
  have := h.ne
  by_cases hx : v = x <;> by_cases hy : v = y <;>
    simp_all [incMatrix_apply', mk'_mem_incidenceSet_iff]

variable {G} in
/-- The columns of the incidence matrix outside the edges are zero. -/
theorem col_incMatrix_of_notMem_edgeSet {R : Type*} [Zero R] [One R] {e : Sym2 V}
    (he : e ∉ G.edgeSet) : (G.incMatrix R).col e = 0 := by
  ext v
  simp [incMatrix_apply', incidenceSet, he]

/-- The unsigned incidence matrix of `G`: Mathlib's vertex-edge incidence matrix `incMatrix`
with its columns restricted to the edges of `G`. -/
def unsignedIncMatrix (R : Type*) [Zero R] [One R] : Matrix V G.edgeSet R :=
  (G.incMatrix R).submatrix id Subtype.val

/-- The unsigned incidence matrix is the restriction of `incMatrix` to the columns at the
edges. -/
theorem unsignedIncMatrix_def (R : Type*) [Zero R] [One R] :
    G.unsignedIncMatrix R = (G.incMatrix R).submatrix id Subtype.val :=
  (rfl)

/-- The entries of the unsigned incidence matrix are those of `incMatrix`. -/
theorem unsignedIncMatrix_apply_eq_incMatrix {R : Type*} [Zero R] [One R] (x : V)
    (e : G.edgeSet) : G.unsignedIncMatrix R x e = G.incMatrix R x e :=
  (rfl)

/-- The entry of the unsigned incidence matrix at a vertex `x` and an edge `e` is `1` when `x`
is an endpoint of `e` and `0` otherwise. -/
@[simp]
theorem unsignedIncMatrix_apply {R : Type*} [Zero R] [One R] (x : V) (e : G.edgeSet) :
    G.unsignedIncMatrix R x e = if x ∈ (e : Sym2 V) then 1 else 0 := by
  rw [unsignedIncMatrix_apply_eq_incMatrix, incMatrix_apply, Set.indicator_apply]
  simp [incidenceSet, e.property]

/-- An entry of the unsigned incidence matrix is `0` exactly when `x` is not an endpoint
of `e`. -/
theorem unsignedIncMatrix_apply_eq_zero_iff {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {x : V} {e : G.edgeSet} : G.unsignedIncMatrix R x e = 0 ↔ x ∉ (e : Sym2 V) := by
  simp

/-- An entry of the unsigned incidence matrix is `1` exactly when `x` is an endpoint of `e`. -/
theorem unsignedIncMatrix_apply_eq_one_iff {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {x : V} {e : G.edgeSet} : G.unsignedIncMatrix R x e = 1 ↔ x ∈ (e : Sym2 V) := by
  simp

/-- The product `U Uᵀ` of the unsigned incidence matrix with its transpose is the product of
`incMatrix` with its transpose, since the columns of `incMatrix` outside the edges are zero. -/
theorem unsignedIncMatrix_mul_transpose_eq_incMatrix_mul_transpose (R : Type*)
    [NonAssocSemiring R] [Fintype V] :
    G.unsignedIncMatrix R * (G.unsignedIncMatrix R)ᵀ = G.incMatrix R * (G.incMatrix R)ᵀ := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, unsignedIncMatrix_apply_eq_incMatrix]
  rw [← sum_subtype G.edgeFinset (fun _ ↦ mem_edgeFinset)
    (fun e ↦ G.incMatrix R i e * G.incMatrix R j e)]
  refine sum_subset (subset_univ _) fun e _ he ↦ ?_
  rw [incMatrix_of_notMem_incidenceSet, zero_mul]
  exact fun h ↦ he (mem_edgeFinset.2 h.1)

/-- The unsigned incidence matrix is preserved by every map sending `0` to `0` and `1` to `1`,
for example a cast. -/
theorem unsignedIncMatrix_map {R S : Type*} [Zero R] [One R] [Zero S] [One S] {f : R → S}
    (h₀ : f 0 = 0) (h₁ : f 1 = 1) : (G.unsignedIncMatrix R).map f = G.unsignedIncMatrix S := by
  ext x e
  simp [apply_ite f, h₀, h₁]

/-- The unsigned incidence matrix sends an edge vector `x` to the vector of the sums of `x` over
the edges at each vertex. -/
theorem unsignedIncMatrix_mulVec {R : Type*} [NonAssocSemiring R] [Fintype G.edgeSet]
    (x : G.edgeSet → R) :
    G.unsignedIncMatrix R *ᵥ x = fun v ↦ ∑ e : G.edgeSet, G.incMatrix R v e * x e :=
  (rfl)

end SimpleGraph
