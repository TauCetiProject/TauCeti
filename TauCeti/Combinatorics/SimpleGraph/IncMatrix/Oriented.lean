/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import TauCeti.Combinatorics.Graph.Serre.Cycle.Basis
public import TauCeti.Combinatorics.SimpleGraph.Dart.Matrix
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Orientation
import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The oriented incidence matrix of a simple graph

An orientation `O` of a simple graph `G` chooses one dart over each edge. The oriented incidence
matrix `B = G.orientedIncMatrix O R` has a row for each vertex and a column for each chosen dart:
the column of a dart `d` from `d.fst` to `d.snd` is `e_{d.fst} - e_{d.snd}`. It is the difference
of the start and end matrices of the darts (`SimpleGraph.dartFstMatrix`,
`SimpleGraph.dartSndMatrix`), restricted to the chosen darts.

The Laplacian factors as `L = B Bᵀ` over every ring, whatever the orientation. Each column of `B`
has one entry `1`, one entry `-1` and zeros elsewhere, so `B` is totally unimodular: its square
minors are `0`, `1` or `-1`. The transpose
`Bᵀ` sends a vertex function `f` to its differences `f d.fst - f d.snd` along the chosen darts;
on the indicator of a vertex set `S` this is the cut vector of `S`, which is `1` on the chosen
darts leaving `S` and `-1` on those entering it.

Up to sign, `B` is Tau Ceti's incidence boundary `TauCeti.SerreGraph.incidenceBoundary` of the
Serre graph `G.toSerreGraph` on the chosen darts, which sends a dart to `e_{d.snd} - e_{d.fst}`.
Through this identification the cycle rank of Serre graphs computes the kernel of `B`, the cycle
space: its dimension plus the number `n` of vertices is the number `m` of edges plus the number
`c` of connected components. Over a field the rank of `B` is therefore `n - c`. Over a field the
range of `Bᵀ`, the cut space, is the orthogonal complement of the cycle space for the dot product;
this is `Matrix.mem_range_mulVecLin_transpose_iff` applied to `B`. The cut vectors `Bᵀ 𝟙_S` lie
in the cut space, so they are orthogonal to the cycle space.

## Main definitions

* `SimpleGraph.orientedIncMatrix`: the oriented incidence matrix of an orientation.

## Main results

* `SimpleGraph.orientedIncMatrix_mul_transpose`: `B Bᵀ = L`.
* `SimpleGraph.isTotallyUnimodular_orientedIncMatrix`: `B` is totally unimodular.
* `SimpleGraph.lapMatrix_eq_sum_edgeLapMatrix`: the ordinary Laplacian over an additive
  commutative group with one is the sum of its edge contributions.
* `SimpleGraph.transpose_orientedIncMatrix_mulVec_apply`: `(Bᵀ f) d = f d.fst - f d.snd`.
* `Set.transpose_orientedIncMatrix_mulVec_indicator_apply_eq_ite`: the entries of the cut
  vector `Bᵀ 𝟙_S` are given by membership of the two ends of each chosen dart in `S`.
* `SimpleGraph.incidenceBoundary_eq_neg_mulVec`: the incidence boundary of the Serre graph of `G`
  on the chosen darts is `-B`.
* `SimpleGraph.ker_incidenceBoundary_eq_comap`: the cycle module of the Serre graph of `G` on the
  chosen darts is the kernel of `B`.
* `SimpleGraph.finrank_ker_mulVecLin_orientedIncMatrix_add_card`: `dim ker B + n = m + c` over
  every nontrivial commutative ring.
* `SimpleGraph.rank_orientedIncMatrix`: over a field, `B` has rank `n - c`.
* `SimpleGraph.mem_range_transpose_orientedIncMatrix_iff`: over a field, the range of `Bᵀ` (the
  cut space) consists of the vectors orthogonal to the kernel of `B` (the cycle space).
* `Set.transpose_orientedIncMatrix_mulVec_indicator_mem_range`,
  `Set.transpose_orientedIncMatrix_mulVec_indicator_dotProduct_eq_zero`: the cut vector `Bᵀ 𝟙_S`
  lies in the range of `Bᵀ` and is orthogonal to the kernel of `B`.

## References

* R. B. Bapat, *Graphs and Matrices*, 2nd ed., Springer, 2014: the introduction to Chapter 2
  (the incidence matrix), Theorem 2.3 (its rank) and the introduction to Chapter 4 (`L = QQᵀ`).
* C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer, 2001, §8.3, Theorem 14.1.1 and §14.2.
-/

public section

open Finset Matrix TauCeti

namespace TauCeti.DoubledQuiver.Orientation

variable {V : Type*} {G : SimpleGraph V}

/-- The chosen darts of an orientation of `G`, as edges of the Serre graph of `G`, join exactly
the adjacent vertices of `G`. -/
@[simp]
theorem supportGraph_toSerreGraph (O : Orientation G) :
    G.toSerreGraph.supportGraph O.carrier = G := by
  ext x y
  simp only [SerreGraph.supportGraph_adj, SimpleGraph.toSerreGraph_src,
    SimpleGraph.toSerreGraph_tgt]
  constructor
  · rintro ⟨-, ⟨d, -, rfl, rfl⟩ | ⟨d, -, rfl, rfl⟩⟩
    exacts [d.adj, d.adj.symm]
  · intro h
    refine ⟨h.ne, ?_⟩
    by_cases hd : (⟨(x, y), h⟩ : G.Dart) ∈ O
    · exact .inl ⟨_, hd, rfl, rfl⟩
    · exact .inr ⟨_, (O.symm_mem_iff_notMem _).2 hd, rfl, rfl⟩

end TauCeti.DoubledQuiver.Orientation

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (O : DoubledQuiver.Orientation G)

/-- The oriented incidence matrix of an orientation `O` of `G`: the column of a chosen dart `d`
is `e_{d.fst} - e_{d.snd}`. It is the difference of the start and end matrices of the darts,
restricted to the chosen darts. -/
def orientedIncMatrix (R : Type*) [AddGroupWithOne R] : Matrix V O.carrier R :=
  (G.dartFstMatrix R - G.dartSndMatrix R).submatrix id Subtype.val

variable {G O}

section AddGroupWithOne

variable {R : Type*} [AddGroupWithOne R]

/-- The oriented incidence matrix is the difference of the start and end matrices of the darts,
restricted to the chosen darts. -/
theorem orientedIncMatrix_def :
    G.orientedIncMatrix O R = (G.dartFstMatrix R - G.dartSndMatrix R).submatrix id Subtype.val :=
  (rfl)

/-- The entry of the oriented incidence matrix at a vertex `x` and a chosen dart `d` is `1` if
`d` starts at `x`, `-1` if `d` ends at `x`, and `0` otherwise. -/
theorem orientedIncMatrix_apply (x : V) (d : O.carrier) :
    G.orientedIncMatrix O R x d =
      (if d.val.fst = x then 1 else 0) - (if d.val.snd = x then 1 else 0) := by
  simp [orientedIncMatrix]

/-- A chosen dart has entry `1` at the vertex where it starts. -/
@[simp]
theorem orientedIncMatrix_apply_fst (d : O.carrier) :
    G.orientedIncMatrix O R d.val.fst d = 1 := by
  simp [orientedIncMatrix_apply, d.val.adj.ne.symm]

/-- A chosen dart has entry `-1` at the vertex where it ends. -/
@[simp]
theorem orientedIncMatrix_apply_snd (d : O.carrier) :
    G.orientedIncMatrix O R d.val.snd d = -1 := by
  simp [orientedIncMatrix_apply, d.val.adj.ne]

/-- A chosen dart has entry `0` at every vertex other than its two ends. -/
theorem orientedIncMatrix_apply_of_ne {x : V} {d : O.carrier} (hfst : d.val.fst ≠ x)
    (hsnd : d.val.snd ≠ x) : G.orientedIncMatrix O R x d = 0 := by
  simp [orientedIncMatrix_apply, hfst, hsnd]

/-- Each column of the oriented incidence matrix has exactly two nonzero entries, at the two ends
of its dart. -/
theorem orientedIncMatrix_apply_eq_zero_iff [NeZero (1 : R)] {x : V} {d : O.carrier} :
    G.orientedIncMatrix O R x d = 0 ↔ d.val.fst ≠ x ∧ d.val.snd ≠ x := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => orientedIncMatrix_apply_of_ne h.1 h.2⟩ <;> rintro rfl
  · exact one_ne_zero (h ▸ orientedIncMatrix_apply_fst d).symm
  · exact neg_ne_zero.2 one_ne_zero (h ▸ orientedIncMatrix_apply_snd d).symm

/-- The oriented incidence matrix is preserved by any additive map sending `1` to `1`. -/
@[simp]
theorem orientedIncMatrix_map {S F : Type*} [AddGroupWithOne S] [FunLike F R S]
    [AddMonoidHomClass F R S] [OneHomClass F R S] (f : F) :
    (G.orientedIncMatrix O R).map f = G.orientedIncMatrix O S := by
  ext x d
  simp [orientedIncMatrix_apply, apply_ite f]

end AddGroupWithOne

/-- Each column of the oriented incidence matrix sums to zero. -/
@[simp]
theorem sum_orientedIncMatrix_apply [Fintype V] {R : Type*} [AddCommGroupWithOne R]
    (d : O.carrier) : ∑ x, G.orientedIncMatrix O R x d = 0 := by
  simp [orientedIncMatrix_apply, sum_sub_distrib]

/-- **The oriented incidence matrix is totally unimodular**, over every commutative ring: each
column has one entry `1`, one entry `-1` and zeros elsewhere, so every square minor is `0`, `1`
or `-1`. -/
theorem isTotallyUnimodular_orientedIncMatrix (R : Type*) [CommRing R] :
    (G.orientedIncMatrix O R).IsTotallyUnimodular :=
  isTotallyUnimodular_of_col_eq_indicator_sub_indicator fun d =>
    ⟨{d.val.fst}, {d.val.snd}, Set.subsingleton_singleton, Set.subsingleton_singleton, fun x => by
      simp [orientedIncMatrix_apply, Set.indicator, eq_comm]⟩

section NonAssocRing

variable {R : Type*} [NonAssocRing R]

/-- The transposed oriented incidence matrix sends a vertex function to its differences along
the chosen darts. On the indicator of a vertex set `S`, this is the cut vector of `S`: `1` on the
chosen darts leaving `S`, `-1` on those entering `S` and `0` on the others. -/
@[simp]
theorem transpose_orientedIncMatrix_mulVec_apply [Fintype V] (f : V → R) (d : O.carrier) :
    ((G.orientedIncMatrix O R)ᵀ *ᵥ f) d = f d.val.fst - f d.val.snd := by
  simp [mulVec, dotProduct, orientedIncMatrix_apply, sub_mul, sum_sub_distrib]

/-- The transpose of the oriented incidence matrix sends the indicator of `S` to its cut vector:
a chosen dart contributes `1` when it leaves `S`, `-1` when it enters `S`, and `0` otherwise. -/
theorem _root_.Set.transpose_orientedIncMatrix_mulVec_indicator_apply_eq_ite [Fintype V]
    (S : Set V) [DecidablePred (· ∈ S)] (d : O.carrier) :
    ((G.orientedIncMatrix O R)ᵀ *ᵥ S.indicator (1 : V → R)) d =
      if d.val.fst ∈ S ∧ d.val.snd ∉ S then 1
      else if d.val.fst ∉ S ∧ d.val.snd ∈ S then -1 else 0 := by
  rw [transpose_orientedIncMatrix_mulVec_apply]
  by_cases hfst : d.val.fst ∈ S <;> by_cases hsnd : d.val.snd ∈ S <;>
    simp [hfst, hsnd]

/-- The constant vertex function has no differences: `Bᵀ 𝟙 = 0`. -/
@[simp]
theorem transpose_orientedIncMatrix_mulVec_one [Fintype V] :
    (G.orientedIncMatrix O R)ᵀ *ᵥ 1 = 0 := by
  ext d
  simp

/-- The oriented incidence matrix sends a function on the chosen darts to the excess of its
values on the darts leaving a vertex over its values on the darts entering it. -/
theorem orientedIncMatrix_mulVec_apply [Fintype O.carrier] (c : O.carrier → R) (x : V) :
    (G.orientedIncMatrix O R *ᵥ c) x =
      ∑ d with d.val.fst = x, c d - ∑ d with d.val.snd = x, c d := by
  simp [mulVec, dotProduct, orientedIncMatrix_apply, sub_mul, sum_sub_distrib, sum_filter]

/-- **The Laplacian factors through the oriented incidence matrix**: `B Bᵀ = L`, for every
orientation. -/
theorem orientedIncMatrix_mul_transpose [Fintype V] [DecidableRel G.Adj] [Fintype O.carrier] :
    G.orientedIncMatrix O R * (G.orientedIncMatrix O R)ᵀ = G.lapMatrix R := by
  -- `L = S Sᵀ - S Tᵀ` is a sum over all darts.
  have hL : G.lapMatrix R = G.dartFstMatrix R * (G.dartFstMatrix R - G.dartSndMatrix R)ᵀ := by
    rw [transpose_sub, Matrix.mul_sub, dartFstMatrix_mul_transpose_dartFstMatrix,
      dartFstMatrix_mul_transpose_dartSndMatrix, lapMatrix]
  -- Split it into the chosen darts and their reversals: the reversal of `d` contributes the
  -- remaining terms of `B x d * B y d`.
  ext x y
  simp only [hL, Matrix.mul_apply, ← O.sum_add_sum_symm, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp only [orientedIncMatrix_apply, transpose_apply, Matrix.sub_apply, dartFstMatrix_apply,
    dartSndMatrix_apply, Dart.symm_toProd, Prod.fst_swap, Prod.snd_swap]
  split_ifs <;> simp

end NonAssocRing

/-- Over an additive commutative group with one, the Laplacian `G.lapMatrix R` is the sum of
`e.edgeLapMatrix R` over `e ∈ G.edgeFinset`. -/
theorem lapMatrix_eq_sum_edgeLapMatrix [Fintype V] [DecidableRel G.Adj]
    (R : Type*) [AddCommGroupWithOne R] :
    G.lapMatrix R = ∑ e ∈ G.edgeFinset, e.edgeLapMatrix R := by
  classical
  have h : G.lapMatrix ℤ = ∑ e ∈ G.edgeFinset, e.edgeLapMatrix ℤ := by
    let : LinearOrder V := (Fintype.equivFin V).linearOrder
    let O := TauCeti.DoubledQuiver.Orientation.ofLinearOrder (G := G)
    let : Fintype O.carrier := Fintype.ofFinite _
    rw [← G.orientedIncMatrix_mul_transpose (O := O), ← O.sum_edge]
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, Matrix.sum_apply]
    refine sum_congr rfl fun d _ ↦ ?_
    simp only [orientedIncMatrix_apply, Dart.edge, Sym2.edgeLapMatrix_mk, vecMulVec_apply,
      Pi.sub_apply, Pi.single_apply, eq_comm]
  ext i j
  calc
    G.lapMatrix R i j = (G.lapMatrix ℤ i j : R) := by
      simp only [lapMatrix, Matrix.sub_apply, degMatrix, diagonal_apply, adjMatrix_apply,
        Int.cast_sub]
      split_ifs <;> simp
    _ = _ := by
      simp only [h, Matrix.sum_apply, Int.cast_sum]
      refine sum_congr rfl fun e _ ↦ ?_
      by_cases he : ¬ e.IsDiag ∧ i ∈ e ∧ j ∈ e <;> by_cases hij : i = j <;>
        simp [he, hij]

/-- **The bridge to the incidence boundary of Serre graphs.** The incidence boundary of the Serre
graph of `G` on the chosen darts of `O` is `-B`: it sends a dart `d` to `e_{d.snd} - e_{d.fst}`. -/
theorem incidenceBoundary_eq_neg_mulVec [Fintype O.carrier] {R : Type*} [Ring R]
    (c : O.carrier → R) :
    ⇑(G.toSerreGraph.incidenceBoundary O.carrier R (Finsupp.equivFunOnFinite.symm c)) =
      -(G.orientedIncMatrix O R *ᵥ c) := by
  ext x
  simp only [Finsupp.equivFunOnFinite_symm_eq_sum, map_sum, SerreGraph.incidenceBoundary_single,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_sub,
    Pi.sub_apply, Finsupp.single_apply, toSerreGraph_src, toSerreGraph_tgt, Pi.neg_apply, mulVec,
    dotProduct, orientedIncMatrix_apply, ← sum_neg_distrib]
  refine sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

/-- The cycle module of the Serre graph of `G` on the chosen darts of `O` is the kernel of the
oriented incidence matrix, read on finitely supported functions on the chosen darts. -/
theorem ker_incidenceBoundary_eq_comap [Fintype O.carrier] (R : Type*) [CommRing R] :
    (G.toSerreGraph.incidenceBoundary O.carrier R).ker =
      (LinearMap.ker (G.orientedIncMatrix O R).mulVecLin).comap
        (Finsupp.linearEquivFunOnFinite R R O.carrier).toLinearMap := by
  ext c
  have hb := incidenceBoundary_eq_neg_mulVec (G := G) (O := O) (R := R) c
  simp only [Finsupp.equivFunOnFinite_symm_coe] at hb
  simp only [LinearMap.mem_ker, ← DFunLike.coe_fn_eq, hb, Finsupp.coe_zero, neg_eq_zero,
    Submodule.mem_comap, LinearEquiv.coe_toLinearMap, Matrix.mulVecLin_apply]
  -- The goal is now `B *ᵥ ⇑c = 0 ↔ B *ᵥ linearEquivFunOnFinite c = 0`, closed by
  -- `Finsupp.linearEquivFunOnFinite_apply`. That lemma cannot fire here: `c` is indexed by
  -- `O.carrier` as a set of edges of `G.toSerreGraph` and the equivalence by `O.carrier` as a set
  -- of darts, and these types agree only after unfolding `toSerreGraph`.
  exact Iff.rfl

/-- **The dimension of the cycle space.** Over a nontrivial commutative ring, the kernel of the
oriented incidence matrix has dimension `m - n + c`, stated additively: its dimension plus the
number of vertices is the number of edges plus the number of connected components. -/
theorem finrank_ker_mulVecLin_orientedIncMatrix_add_card [Fintype V] [DecidableRel G.Adj]
    [Fintype O.carrier] (R : Type*) [CommRing R] [Nontrivial R] :
    Module.finrank R (LinearMap.ker (G.orientedIncMatrix O R).mulVecLin) + Fintype.card V =
      #G.edgeFinset + Nat.card G.ConnectedComponent := by
  have h := SerreGraph.finrank_ker_incidenceBoundary_add_card (Γ := G.toSerreGraph)
    (O := O.carrier) (R := R)
  -- The kernel occurs in the type of the module whose rank is taken, so `simp` cannot rewrite it.
  rw [ker_incidenceBoundary_eq_comap, Submodule.comap_equiv_eq_map_symm,
    LinearEquiv.finrank_map_eq] at h
  simp only [O.supportGraph_toSerreGraph, Nat.card_eq_fintype_card (α := G.toSerreGraph.V),
    Nat.card_eq_fintype_card (α := O.carrier), O.card_carrier] at h
  exact h

/-- **The rank of the oriented incidence matrix.** Over a field, the oriented incidence matrix of
a graph with `n` vertices and `c` connected components has rank `n - c`. -/
theorem rank_orientedIncMatrix [Fintype V] (K : Type*) [Field K] :
    (G.orientedIncMatrix O K).rank = Fintype.card V - Nat.card G.ConnectedComponent := by
  classical
  let := Fintype.ofFinite O.carrier
  have hker := finrank_ker_mulVecLin_orientedIncMatrix_add_card (O := O) K
  have hrank := (G.orientedIncMatrix O K).finrank_ker_mulVecLin
  have hle := (G.orientedIncMatrix O K).rank_le_card_width
  rw [O.card_carrier] at hrank hle
  omega

/-- **The cut space is the orthogonal complement of the cycle space.** Over a field, a function
on the chosen darts lies in the range of `Bᵀ` exactly when its dot product with every vector of
the kernel of `B` vanishes. -/
theorem mem_range_transpose_orientedIncMatrix_iff [Fintype V] [Fintype O.carrier] {K : Type*}
    [Field K] (f : O.carrier → K) :
    f ∈ LinearMap.range (G.orientedIncMatrix O K)ᵀ.mulVecLin ↔
      ∀ g ∈ LinearMap.ker (G.orientedIncMatrix O K).mulVecLin, f ⬝ᵥ g = 0 :=
  mem_range_mulVecLin_transpose_iff _ f

/-- The cut vector `Bᵀ 𝟙_S` of a vertex set `S` lies in the cut space, the range of `Bᵀ`. -/
theorem _root_.Set.transpose_orientedIncMatrix_mulVec_indicator_mem_range [Fintype V]
    {R : Type*} [CommRing R] (S : Set V) :
    (G.orientedIncMatrix O R)ᵀ *ᵥ S.indicator 1 ∈
      LinearMap.range (G.orientedIncMatrix O R)ᵀ.mulVecLin := by
  rw [← mulVecLin_apply]
  exact LinearMap.mem_range_self _ _

/-- The cut vector `Bᵀ 𝟙_S` of a vertex set `S` is orthogonal to each vector of the cycle space,
the kernel of `B`. -/
theorem _root_.Set.transpose_orientedIncMatrix_mulVec_indicator_dotProduct_eq_zero [Fintype V]
    [Fintype O.carrier] {R : Type*} [CommRing R] (S : Set V) {g : O.carrier → R}
    (hg : g ∈ LinearMap.ker (G.orientedIncMatrix O R).mulVecLin) :
    (G.orientedIncMatrix O R)ᵀ *ᵥ S.indicator 1 ⬝ᵥ g = 0 := by
  rw [LinearMap.mem_ker, mulVecLin_apply] at hg
  rw [dotProduct_comm, dotProduct_transpose_mulVec, hg, dotProduct_zero]

end SimpleGraph
