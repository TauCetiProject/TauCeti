/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Combinatorics.SimpleGraph.Sum
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.LinearAlgebra.Matrix.Rank.Submatrix

/-!
# The rank of the incidence matrix of a bipartite graph

A linear relation between the rows of the vertex-edge incidence matrix of a graph is a finitely
supported function on the vertices whose values add to zero along every edge. Such a function
vanishes on a whole connected component as soon as it vanishes at one of its vertices. So the rows
at a set `s` of vertices are linearly independent if `s` contains no finite connected component.
For a bipartite graph this is also necessary, since a two-colouring gives a relation `∑ ± row = 0`
on every finite component. The rank of the incidence matrix of a finite bipartite graph is the
number of vertices minus the number of connected components, over every field and over `ℤ`.

Up to zero columns, the matrix of row and column sums of `m × n` tables is the incidence matrix of
the complete bipartite graph. So it has rank `m + n - 1`, and any `m + n - 1` of its `m + n` rows
are linearly independent.

A graph that is not bipartite can have a larger rank: over `ℚ` the three edge columns of the
incidence matrix of a triangle are linearly independent.

## Main results

* `SimpleGraph.linearIndepOn_row_incMatrix`: the rows at a set of vertices which contains no finite
  connected component are linearly independent, over every ring.
* `SimpleGraph.IsBipartite.linearIndepOn_row_incMatrix_iff`: for a bipartite graph this condition
  is also necessary.
* `SimpleGraph.IsBipartite.rank_incMatrix`: the incidence matrix of a bipartite graph with `n`
  vertices and `c` connected components has rank `n - c`.
* `SimpleGraph.rank_incMatrix_completeBipartiteGraph`: the incidence matrix of `K_{m,n}` has rank
  `m + n - 1`.
* `SimpleGraph.rank_submatrix_incMatrix` and
  `SimpleGraph.linearIndepOn_row_submatrix_incMatrix_iff`: leaving out columns outside the edges
  changes neither the rank nor the linear independence of rows.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer, 2001, Theorem 8.2.1, for the rank
  over the real numbers of the incidence matrix of an arbitrary graph.
-/

public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

section Columns

variable {R ι : Type*}

/-- The column of the incidence matrix at an edge has the entry `1` at its two ends. -/
theorem col_incMatrix_mk [AddZeroClass R] [One R] {x y : V} (h : G.Adj x y) :
    (G.incMatrix R).col s(x, y) = Pi.single x 1 + Pi.single y 1 := by
  ext v
  have := h.ne
  by_cases hx : v = x <;> by_cases hy : v = y <;>
    simp_all [incMatrix_apply', mk'_mem_incidenceSet_iff]

/-- The columns of the incidence matrix outside the edges are zero. -/
theorem col_incMatrix_of_notMem_edgeSet [Zero R] [One R] {e : Sym2 V} (he : e ∉ G.edgeSet) :
    (G.incMatrix R).col e = 0 := by
  ext v
  simp [incMatrix_apply', incidenceSet, he]

/-- **Leaving out columns outside the edges.** A choice of columns of the incidence matrix which
contains every edge has the rank of the whole matrix. -/
theorem rank_submatrix_incMatrix [Semiring R] {f : ι → Sym2 V}
    (hf : G.edgeSet ⊆ Set.range f) :
    ((G.incMatrix R).submatrix id f).rank = (G.incMatrix R).rank :=
  rank_submatrix_id_of_col_eq_zero fun _ he ↦ col_incMatrix_of_notMem_edgeSet (mt (@hf _) he)

/-- For a choice of columns of the incidence matrix which contains every edge, a set of rows is
linearly independent exactly when it is in the whole matrix. -/
theorem linearIndepOn_row_submatrix_incMatrix_iff [Semiring R] {f : ι → Sym2 V}
    (hf : G.edgeSet ⊆ Set.range f) {s : Set V} :
    LinearIndepOn R ((G.incMatrix R).submatrix id f).row s ↔
      LinearIndepOn R (G.incMatrix R).row s :=
  linearIndepOn_row_submatrix_id_iff fun _ he ↦
    col_incMatrix_of_notMem_edgeSet (mt (@hf _) he)

end Columns

section LinearIndependence

variable {R : Type*}

/-- **Linear relations between the rows of the incidence matrix.** A linear combination of the rows
is zero exactly when its coefficients add to zero along every edge. -/
theorem linearCombination_row_incMatrix_eq_zero_iff [Semiring R] {l : V →₀ R} :
    Finsupp.linearCombination R (G.incMatrix R).row l = 0 ↔
      ∀ ⦃x y⦄, G.Adj x y → l x + l y = 0 := by
  have hcol (e : Sym2 V) : Finsupp.linearCombination R (G.incMatrix R).row l e =
      l.sum fun v a ↦ a * (G.incMatrix R).col e v := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  have key (x y : V) (h : G.Adj x y) :
      Finsupp.linearCombination R (G.incMatrix R).row l s(x, y) = l x + l y := by
    rw [hcol, col_incMatrix_mk h]
    simp [Finsupp.sum, mul_add, Finset.sum_add_distrib, Pi.single_apply]
  refine ⟨fun h x y hxy ↦ by rw [← key x y hxy, h, Pi.zero_apply], fun h ↦ funext fun e ↦ ?_⟩
  by_cases he : e ∈ G.edgeSet
  · induction e with
    | mk x y => rw [key x y he, h he, Pi.zero_apply]
  · simp [hcol, -col_apply, col_incMatrix_of_notMem_edgeSet he]

variable [Ring R] {s : Set V}

/-- **Independent rows of the incidence matrix.** The rows of the incidence matrix of a graph at a
set `s` of vertices are linearly independent if no finite connected component is contained in
`s`. -/
theorem linearIndepOn_row_incMatrix
    (h : ∀ c : G.ConnectedComponent, c.supp ⊆ s → c.supp.Infinite) :
    LinearIndepOn R (G.incMatrix R).row s := by
  refine linearIndepOn_iff.2 fun l hl h0 ↦ Finsupp.ext fun v ↦ ?_
  rw [linearCombination_row_incMatrix_eq_zero_iff] at h0
  -- The component of `v` has a vertex outside the support of `l`.
  obtain ⟨w, hw, hlw⟩ : ∃ w ∈ (G.connectedComponentMk v).supp, l w = 0 := by
    by_cases hs : (G.connectedComponentMk v).supp ⊆ s
    · obtain ⟨w, hw, hlw⟩ := (h _ hs).exists_notMem_finset l.support
      exact ⟨w, hw, Finsupp.notMem_support_iff.1 hlw⟩
    · obtain ⟨w, hw, hws⟩ := Set.not_subset.1 hs
      exact ⟨w, hw, (Finsupp.mem_supported' R l).1 hl w hws⟩
  exact (ConnectedComponent.exact hw).eq_zero_of_forall_adj_add_eq_zero h0 hlw

/-- The rows of the incidence matrix of a connected graph at all vertices but one are linearly
independent. -/
theorem Preconnected.linearIndepOn_row_incMatrix_compl_singleton (hG : G.Preconnected) (z : V) :
    LinearIndepOn R (G.incMatrix R).row {z}ᶜ :=
  linearIndepOn_row_incMatrix fun c hc ↦ absurd rfl <| hc <|
    c.ind fun v ↦ ConnectedComponent.sound (hG z v)

/-- **Independent rows of the incidence matrix of a bipartite graph.** The rows at a set `s` of
vertices are linearly independent exactly when no finite connected component is contained in
`s`. -/
theorem IsBipartite.linearIndepOn_row_incMatrix_iff [Nontrivial R] (hG : G.IsBipartite) :
    LinearIndepOn R (G.incMatrix R).row s ↔
      ∀ c : G.ConnectedComponent, c.supp ⊆ s → c.supp.Infinite := by
  refine ⟨fun h c hc hfin ↦ ?_, linearIndepOn_row_incMatrix⟩
  classical
  -- The signs of a two-colouring of the component `c` are the coefficients of a relation.
  obtain ⟨ε, hε, hε₁⟩ := hG.exists_sign (R := R)
  let l : V →₀ R := Finsupp.ofSupportFinite (c.supp.indicator ε)
    (hfin.subset Set.support_indicator_subset)
  have hl : l = 0 := by
    refine linearIndepOn_iff.1 h l ((Finsupp.mem_supported' R l).2 fun v hv ↦
      Set.indicator_of_notMem (fun hv' ↦ hv (hc hv')) ε)
      (linearCombination_row_incMatrix_eq_zero_iff.2 fun x y hxy ↦ ?_)
    have hxy' := c.mem_supp_congr_adj hxy
    by_cases hx : x ∈ c.supp
    · simp [l, Finsupp.ofSupportFinite_coe, hx, hxy'.1 hx, hε hxy]
    · simp [l, Finsupp.ofSupportFinite_coe, hx, mt hxy'.2 hx]
  obtain ⟨v, hv⟩ := c.nonempty_supp
  have hv0 := DFunLike.congr_fun hl v
  rw [Finsupp.ofSupportFinite_coe, Set.indicator_of_mem hv, zero_apply] at hv0
  rcases hε₁ v with h | h <;> simp [h] at hv0

end LinearIndependence

section Rank

/-- If the signs `ε` change along every edge, then the column span of the incidence matrix contains
`ε v e_v - ε w e_w` for all vertices `v` and `w` of one connected component. -/
private theorem single_sub_single_mem_span_col_incMatrix {R : Type*} [Ring R] {ε : V → R}
    (hε : ∀ ⦃v w⦄, G.Adj v w → ε v = -ε w) {v w : V} (h : G.Reachable v w) :
    Pi.single v (ε v) - Pi.single w (ε w) ∈
      Submodule.span R (Set.range (G.incMatrix R).col) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => simp
  | @cons u v w huv _ ih =>
    have hcol : ε u • (G.incMatrix R).col s(u, v) = Pi.single u (ε u) - Pi.single v (ε v) := by
      rw [col_incMatrix_mk huv, smul_add, ← Pi.single_smul, ← Pi.single_smul, hε huv.symm,
        Pi.single_neg, sub_neg_eq_add, smul_eq_mul, mul_one]
    rw [← sub_add_sub_cancel _ (Pi.single v (ε v)), ← hcol]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)) ih

/-- If the signs `ε` change along every edge, then every vector `z` in the column span of the
incidence matrix has signed coordinate sum `∑ z v * ε v = 0` over each connected component. -/
private theorem sum_mul_eq_zero_of_mem_span_col_incMatrix [Fintype V] {R : Type*} [Ring R]
    {ε : V → R} (hε : ∀ ⦃v w⦄, G.Adj v w → ε v = -ε w) (c : G.ConnectedComponent)
    [DecidablePred (· ∈ c.supp)] {z : V → R}
    (hz : z ∈ Submodule.span R (Set.range (G.incMatrix R).col)) :
    ∑ v with v ∈ c.supp, z v * ε v = 0 := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨e, rfl⟩ := hz
    by_cases he : e ∈ G.edgeSet
    · induction e with
      | mk x y =>
        have hxy := c.mem_supp_congr_adj he
        rw [col_incMatrix_mk he]
        by_cases hx : x ∈ c.supp
        · simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, hx, hxy.1 hx, hε he]
        · simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, hx, mt hxy.2 hx]
    · rw [col_incMatrix_of_notMem_edgeSet he]
      simp
  | zero => simp
  | add z w _ _ hz hw => simp [add_mul, Finset.sum_add_distrib, hz, hw]
  | smul a z _ hz => simp [mul_assoc, ← Finset.mul_sum, hz]

/-- **The rank of the incidence matrix of a bipartite graph.** Over every ring with the strong rank
condition, for example a field of any characteristic or `ℤ`, the incidence matrix of a bipartite
graph with `n` vertices and `c` connected components has rank `n - c`. -/
theorem IsBipartite.rank_incMatrix [Fintype V] (hG : G.IsBipartite) (R : Type*) [Ring R]
    [StrongRankCondition R] :
    (G.incMatrix R).rank = Fintype.card V - Nat.card G.ConnectedComponent := by
  classical
  obtain ⟨ε, hε, hε₁⟩ := hG.exists_sign (R := R)
  have hsq (v : V) : ε v * ε v = 1 := by rcases hε₁ v with h | h <;> simp [h]
  -- Choose a vertex `q c` in every component `c`. Restriction to the other vertices is an
  -- isomorphism from the column span.
  have hrep (c : G.ConnectedComponent) : ∃ v, G.connectedComponentMk v = c :=
    c.ind fun v ↦ ⟨v, rfl⟩
  choose q hq using hrep
  let M := Submodule.span R (Set.range (G.incMatrix R).col)
  let T : M →ₗ[R] ((Set.range q)ᶜ : Set V) → R := LinearMap.funLeft R R Subtype.val ∘ₗ M.subtype
  have hTapply (z : M) (v : ((Set.range q)ᶜ : Set V)) : T z v = z.val v := rfl
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun z hz ↦ Subtype.ext (funext fun v ↦ ?_)
    have hout (w : V) (hw : w ∉ Set.range q) : z.val w = 0 := by
      rw [← hTapply z ⟨w, hw⟩, hz, Pi.zero_apply]
    by_cases hv : v ∈ Set.range q
    · obtain ⟨c, rfl⟩ := hv
      have hsum := sum_mul_eq_zero_of_mem_span_col_incMatrix hε c z.property
      rw [Finset.sum_eq_single_of_mem (q c) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hq c⟩)
        fun w hw hwc ↦ ?_] at hsum
      · simpa [mul_assoc, hsq] using congrArg (· * ε (q c)) hsum
      · rw [hout w, zero_mul]
        rintro ⟨d, rfl⟩
        exact hwc (congrArg q ((hq d).symm.trans (Finset.mem_filter.1 hw).2))
    · exact hout v hv
  have hsurj : Function.Surjective T := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun R _).span_eq, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    refine ⟨ε v • ⟨_, single_sub_single_mem_span_col_incMatrix hε
      (ConnectedComponent.exact (hq (G.connectedComponentMk v))).symm⟩, funext fun w ↦ ?_⟩
    have hw : (w : V) ≠ q (G.connectedComponentMk v) := fun h ↦ w.property ⟨_, h.symm⟩
    rw [map_smul, Pi.smul_apply, hTapply]
    dsimp only
    rw [Pi.sub_apply, Pi.single_eq_of_ne hw, sub_zero]
    by_cases hvw : w = v <;> simp [Subtype.coe_inj, hvw, hsq]
  have hqinj : Function.Injective q := fun c d h ↦ by rw [← hq c, ← hq d, h]
  rw [← finrank_span_range_col, (LinearEquiv.ofBijective T ⟨hinj, hsurj⟩).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_compl_set, ← Nat.card_eq_fintype_card
      (α := Set.range q), Nat.card_range_of_injective hqinj]

/-- The incidence matrix of the complete bipartite graph `K_{m,n}` with `m, n ≥ 1` has rank
`m + n - 1`. -/
theorem rank_incMatrix_completeBipartiteGraph {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] (R : Type*) [Ring R]
    [StrongRankCondition R] :
    ((completeBipartiteGraph ι κ).incMatrix R).rank = Fintype.card ι + Fintype.card κ - 1 := by
  rw [(IsBipartite.completeBipartiteGraph ι κ).rank_incMatrix,
    card_connectedComponent_eq_one_iff.2 (connected_completeBipartiteGraph ι κ), Fintype.card_sum]

end Rank

end SimpleGraph
