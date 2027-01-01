/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Combinatorics.SimpleGraph.IncMatrix
public import TauCeti.Combinatorics.SimpleGraph.Sum
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.Metric
import TauCeti.LinearAlgebra.Matrix.Rank.Submatrix

/-!
# The rank of the incidence matrix of a bipartite graph

Two linear combinations of the rows of the vertex-edge incidence matrix of a graph are equal exactly
when the sums of their coefficients over the two ends of every edge are equal. If addition in the
coefficients is cancellative, as in a ring or in `ℕ`, then the coefficients agree on a whole
connected component as soon as they agree at one of its vertices. So the rows at a set `s` of
vertices are linearly independent if `s` contains no finite connected component. For a bipartite
graph and nontrivial coefficients this is also necessary, since the rows at the two colour classes
of a finite component have the same sum. The rank of the incidence matrix of a finite bipartite
graph is the number of vertices minus the number of connected components, over every field, over `ℤ`
and over `ℕ`.

Up to zero columns, the matrix of row and column sums of `m × n` tables is the incidence matrix of
the complete bipartite graph. So for `m, n ≥ 1` it has rank `m + n - 1`, and any `m + n - 1` of its
`m + n` rows are linearly independent.

A graph that is not bipartite can have a larger rank: over `ℚ` the three edge columns of the
incidence matrix of a triangle are linearly independent.

## Main results

* `SimpleGraph.linearIndepOn_row_incMatrix`: the rows at a set of vertices which contains no finite
  connected component are linearly independent, over every semiring with cancellative addition.
* `SimpleGraph.IsBipartite.linearIndepOn_row_incMatrix_iff`: for a bipartite graph and a nontrivial
  semiring with cancellative addition, this condition is also necessary.
* `SimpleGraph.IsBipartite.rank_incMatrix`: the incidence matrix of a bipartite graph with `n`
  vertices and `c` connected components has rank `n - c`.
* `SimpleGraph.rank_incMatrix_completeBipartiteGraph`: the incidence matrix of `K_{m,n}` with
  `m, n ≥ 1` has rank `m + n - 1`.
* `SimpleGraph.rank_submatrix_incMatrix` and
  `SimpleGraph.linearIndepOn_row_submatrix_incMatrix_iff`: leaving out columns outside the edges
  changes neither the rank nor the linear independence of rows.
* `Matrix.rank_fromRows_one_submatrix_fst_snd` and
  `Matrix.linearIndepOn_row_fromRows_one_submatrix_fst_snd`: the matrix of row and column sums of
  `m × n` tables with `m, n ≥ 1` has rank `m + n - 1`, and any `m + n - 1` of its rows are linearly
  independent.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer, 2001, Theorem 8.2.1, for the rank
  over the real numbers of the incidence matrix of an arbitrary graph.
* The proof of the rank formula chooses one representative in every connected component and compares
  the other vertices with it. This follows the proof of
  `SimpleGraph.range_dualMap_mulVecLin_orientedIncMatrix`, which does it for the oriented incidence
  matrix; here the two colour classes take the place of the signs.
-/

public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

section Columns

variable {R ι : Type*}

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

variable {R : Type*} [Semiring R]

/-- **Linear relations between the rows of the incidence matrix.** Two linear combinations of the
rows are equal exactly when the sums of their coefficients over the two ends of every edge are
equal. -/
theorem linearCombination_row_incMatrix_eq_iff {l l' : V →₀ R} :
    Finsupp.linearCombination R (G.incMatrix R).row l =
        Finsupp.linearCombination R (G.incMatrix R).row l' ↔
      ∀ ⦃x y⦄, G.Adj x y → l x + l y = l' x + l' y := by
  have hcol (l : V →₀ R) (e : Sym2 V) : Finsupp.linearCombination R (G.incMatrix R).row l e =
      l.sum fun v a ↦ a * (G.incMatrix R).col e v := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  have key (l : V →₀ R) {x y : V} (h : G.Adj x y) :
      Finsupp.linearCombination R (G.incMatrix R).row l s(x, y) = l x + l y := by
    rw [hcol, h.col_incMatrix_mk]
    simp [Finsupp.sum, mul_add, Finset.sum_add_distrib, Pi.single_apply]
  refine ⟨fun h x y hxy ↦ by rw [← key l hxy, h, key l' hxy], fun h ↦ funext fun e ↦ ?_⟩
  by_cases he : e ∈ G.edgeSet
  · induction e with
    | mk x y => rw [key l he, key l' he, h he]
  · simp [hcol, -col_apply, col_incMatrix_of_notMem_edgeSet he]

variable [IsCancelAdd R] {s : Set V}

/-- **Independent rows of the incidence matrix.** The rows of the incidence matrix of a graph at a
set `s` of vertices are linearly independent if no finite connected component is contained in
`s`. -/
theorem linearIndepOn_row_incMatrix
    (h : ∀ c : G.ConnectedComponent, c.supp ⊆ s → c.supp.Infinite) :
    LinearIndepOn R (G.incMatrix R).row s := by
  refine linearIndepOn_iffₛ.2 fun l hl l' hl' hll' ↦ Finsupp.ext fun v ↦ ?_
  rw [linearCombination_row_incMatrix_eq_iff] at hll'
  -- The component of `v` has a vertex outside the supports of `l` and `l'`.
  obtain ⟨w, hw, hlw⟩ : ∃ w ∈ (G.connectedComponentMk v).supp, l w = l' w := by
    by_cases hs : (G.connectedComponentMk v).supp ⊆ s
    · obtain ⟨w, hw, hlw⟩ := (h _ hs).exists_notMem_finset (l.support ∪ l'.support)
      rw [Finset.notMem_union, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hlw
      exact ⟨w, hw, hlw.1.trans hlw.2.symm⟩
    · obtain ⟨w, hw, hws⟩ := Set.not_subset.1 hs
      exact ⟨w, hw, ((Finsupp.mem_supported' R l).1 hl w hws).trans
        ((Finsupp.mem_supported' R l').1 hl' w hws).symm⟩
  -- Equality at `w` spreads along a walk from `w` to `v`.
  obtain ⟨p⟩ := ConnectedComponent.exact hw
  clear hw
  induction p with
  | nil => exact hlw
  | cons hadj _ ih => exact ih (add_left_cancel (hlw ▸ hll' hadj))

/-- The rows of the incidence matrix of a connected graph at all vertices but one are linearly
independent. -/
theorem Preconnected.linearIndepOn_row_incMatrix_compl_singleton (hG : G.Preconnected) (z : V) :
    LinearIndepOn R (G.incMatrix R).row {z}ᶜ :=
  linearIndepOn_row_incMatrix fun c hc ↦ absurd rfl <| hc <|
    c.ind fun v ↦ ConnectedComponent.sound (hG z v)

/-- **Independent rows of the incidence matrix of a bipartite graph.** Over a nontrivial semiring
with cancellative addition, the rows at a set `s` of vertices are linearly independent exactly when
no finite connected component is contained in `s`. -/
theorem IsBipartite.linearIndepOn_row_incMatrix_iff [Nontrivial R] (hG : G.IsBipartite) :
    LinearIndepOn R (G.incMatrix R).row s ↔
      ∀ c : G.ConnectedComponent, c.supp ⊆ s → c.supp.Infinite := by
  refine ⟨fun h c hc hfin ↦ ?_, linearIndepOn_row_incMatrix⟩
  classical
  obtain ⟨C⟩ := hG
  -- The rows at the two colour classes of the component `c` have the same sum.
  let l (i : Fin 2) : V →₀ R := Finsupp.ofSupportFinite ({v ∈ c.supp | C v = i}.indicator 1)
    (hfin.subset (Set.support_indicator_subset.trans (Set.sep_subset _ _)))
  have hlapply (i : Fin 2) (v : V) : l i v = if v ∈ c.supp ∧ C v = i then 1 else 0 := by
    simp [l, Finsupp.ofSupportFinite_coe, Set.indicator_apply]
  have hmem (i : Fin 2) : l i ∈ Finsupp.supported R R s :=
    (Finsupp.mem_supported' R _).2 fun v hv ↦ by
      rw [hlapply, ite_eq_right fun hv' ↦ hv (hc hv'.1)]
  have hl : l 0 = l 1 := by
    refine linearIndepOn_iffₛ.1 h _ (hmem 0) _ (hmem 1)
      (linearCombination_row_incMatrix_eq_iff.2 fun x y hxy ↦ ?_)
    have hxy' := c.mem_supp_congr_adj hxy
    have hC := C.valid hxy
    simp only [hlapply, hxy']
    generalize C x = i, C y = j at hC
    by_cases hy : y ∈ c.supp <;> fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨v, hv⟩ := c.nonempty_supp
  have hv0 := DFunLike.congr_fun hl v
  rw [hlapply, hlapply] at hv0
  generalize C v = i at hv0
  fin_cases i <;> simp_all

end LinearIndependence

section Rank

/-- If every vertex `v` of a finite set `s` is joined by an edge to a vertex `p v` with a smaller
value of `d`, then the columns of the incidence matrix at these edges are linearly independent. -/
private theorem linearIndependent_col_incMatrix {R : Type*} [Semiring R] [IsCancelAdd R]
    {s : Set V} [Finite s] {p : s → V} {d : V → ℕ}
    (hp : ∀ v : s, G.Adj v (p v)) (hd : ∀ v : s, d (p v) < d v) :
    LinearIndependent R fun v : s ↦ (G.incMatrix R).col s(↑v, p v) := by
  classical
  have := Fintype.ofFinite s
  refine Fintype.linearIndependent_iffₛ.2 fun f g hfg ↦ by_contra fun hne ↦ ?_
  -- At a vertex `v` with `f v ≠ g v` and `d v` maximal, the coordinate `v` tells `f` from `g`.
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image {v | f v ≠ g v} (fun v ↦ d v)
    (by simpa [Finset.filter_nonempty_iff] using hne)
  rw [Finset.mem_filter_univ] at hv
  have hcoord (f : s → R) : (∑ w, f w • (G.incMatrix R).col s(↑w, p w)) v =
      f v + ∑ w, if (v : V) = p w then f w else 0 := by
    simp [(hp _).col_incMatrix_mk, -col_apply, Finset.sum_add_distrib, Pi.single_apply,
      Subtype.coe_inj]
  have hv' := congrFun hfg v
  rw [hcoord, hcoord] at hv'
  refine hv (add_right_cancel (hv'.trans (congrArg (g v + ·) ?_)))
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs with hw
  · have hdw : d v < d w := hw ▸ hd w
    by_contra hgf
    exact (hmax w ((Finset.mem_filter_univ w).2 (Ne.symm hgf))).not_gt hdw
  · rfl

/-- Two vectors in the column span of the incidence matrix of a bipartite graph which agree at all
other vertices of the connected component of `u` agree at `u`, because each of them has the same
coordinate sum over both colour classes of the component. -/
private theorem eq_of_mem_span_col_incMatrix [Finite V] {R : Type*} [Semiring R] [IsCancelAdd R]
    (hG : G.IsBipartite) {u : V} {z z' : V → R}
    (hz : z ∈ Submodule.span R (Set.range (G.incMatrix R).col))
    (hz' : z' ∈ Submodule.span R (Set.range (G.incMatrix R).col))
    (h : ∀ v ≠ u, G.Reachable v u → z v = z' v) : z u = z' u := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨C⟩ := hG
  -- `L i` is the coordinate sum over the vertices of colour `i` in the component of `u`.
  let L (i : Fin 2) : (V → R) →ₗ[R] R :=
    Fintype.linearCombination R fun v ↦ if G.Reachable v u ∧ C v = i then 1 else 0
  have hLapply (i : Fin 2) (z : V → R) :
      L i z = ∑ v, if G.Reachable v u ∧ C v = i then z v else 0 := by
    simp [L, Fintype.linearCombination_apply]
  have hL : Set.EqOn (L 0) (L 1) (Set.range (G.incMatrix R).col) := by
    rintro _ ⟨e, rfl⟩
    by_cases he : e ∈ G.edgeSet
    · induction e with
      | mk x y =>
        have hxy : G.Reachable x u ↔ G.Reachable y u :=
          ⟨(Adj.reachable he).symm.trans, (Adj.reachable he).trans⟩
        have hC := C.valid he
        have hLxy (i : Fin 2) : L i ((G.incMatrix R).col s(x, y)) =
            (if G.Reachable x u ∧ C x = i then 1 else 0) +
              if G.Reachable y u ∧ C y = i then 1 else 0 := by
          rw [Adj.col_incMatrix_mk he, map_add]
          simp [L, Fintype.linearCombination_apply_single]
        rw [hLxy, hLxy, hxy]
        generalize C x = i, C y = j at hC
        by_cases hy : G.Reachable y u <;> fin_cases i <;> fin_cases j <;> simp_all
    · rw [col_incMatrix_of_notMem_edgeSet he, map_zero, map_zero]
  have hL' (i : Fin 2) (hi : C u ≠ i) : L i z = L i z' := by
    rw [hLapply, hLapply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with hv
    · exact h v (fun hvu ↦ hi (hvu ▸ hv.2)) hv.1
    · rfl
  have hLu : L (C u) z = L (C u) z' := by
    have h0 := LinearMap.eqOn_span hL hz
    have h1 := LinearMap.eqOn_span hL hz'
    obtain hu | hu : C u = 0 ∨ C u = 1 := by lia
    · rw [hu, h0, h1, hL' 1 (by simp [hu])]
    · rw [hu, ← h0, ← h1, hL' 0 (by simp [hu])]
  rw [hLapply, hLapply, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ u), ite_eq_left ⟨.rfl, rfl⟩,
    ite_eq_left ⟨.rfl, rfl⟩] at hLu
  refine add_right_cancel (hLu.trans (congrArg (z' u + ·) (Finset.sum_congr rfl fun v hv ↦ ?_)))
  split_ifs with hvu
  · exact (h v (Finset.ne_of_mem_erase hv) hvu.1).symm
  · rfl

/-- **The rank of the incidence matrix of a bipartite graph.** Over every semiring with cancellative
addition and the strong rank condition, for example a field of any characteristic, `ℤ` or `ℕ`, the
incidence matrix of a bipartite graph with `n` vertices and `c` connected components has rank
`n - c`. -/
theorem IsBipartite.rank_incMatrix [Fintype V] (hG : G.IsBipartite) (R : Type*) [Semiring R]
    [IsCancelAdd R] [StrongRankCondition R] :
    (G.incMatrix R).rank = Fintype.card V - Nat.card G.ConnectedComponent := by
  classical
  -- Choose a vertex `q c` in every component `c`, and let `s` be the set of the other vertices.
  let q : G.ConnectedComponent → V := Quot.out
  have hq : Function.LeftInverse G.connectedComponentMk q := Quot.out_eq
  let s : Set V := (Set.range q)ᶜ
  have hs : Fintype.card s = Fintype.card V - Nat.card G.ConnectedComponent := by
    rw [Fintype.card_compl_set, ← Nat.card_eq_fintype_card (α := Set.range q),
      Nat.card_range_of_injective hq.injective]
  let M := Submodule.span R (Set.range (G.incMatrix R).col)
  rw [← hs, ← finrank_span_range_col]
  apply le_antisymm
  · -- Restriction to `s` is injective on the column span.
    let T : M →ₗ[R] s → R := LinearMap.funLeft R R Subtype.val ∘ₗ M.subtype
    have hT : Function.Injective T := fun z z' hzz' ↦ Subtype.ext <| funext fun v ↦ by
      have hout (w : V) (hw : w ∈ s) : z.val w = z'.val w := congrFun hzz' ⟨w, hw⟩
      by_cases hv : v ∈ s
      · exact hout v hv
      · obtain ⟨c, rfl⟩ := Set.notMem_compl_iff.1 hv
        refine eq_of_mem_span_col_incMatrix hG z.property z'.property fun w hw hwc ↦ hout w ?_
        rintro ⟨d, rfl⟩
        exact hw (congrArg q (by rw [← hq d, ← hq c, ConnectedComponent.sound hwc]))
    exact (LinearMap.finrank_le_finrank_of_injective hT).trans_eq
      (Module.finrank_fintype_fun_eq_card R)
  · -- Each vertex in `s` has an edge towards the chosen vertex of its component.
    have hstep (v : s) : ∃ u, G.Adj v u ∧
        G.dist (q (G.connectedComponentMk u)) u < G.dist (q (G.connectedComponentMk v)) v := by
      have hne : q (G.connectedComponentMk v) ≠ v := fun h ↦ v.property ⟨_, h⟩
      have hr : G.Reachable (q (G.connectedComponentMk v)) v := ConnectedComponent.exact (hq _)
      obtain ⟨u, hu, hdist⟩ := exists_adj_dist_add_one_eq (hr.pos_dist_of_ne hne).ne'
      refine ⟨u, hu.symm, ?_⟩
      rw [ConnectedComponent.sound hu.reachable]
      lia
    choose p hp hd using hstep
    let w (v : s) : M := ⟨(G.incMatrix R).col s(↑v, p v), Submodule.subset_span ⟨_, rfl⟩⟩
    have hw : LinearIndependent R (M.subtype ∘ w) := linearIndependent_col_incMatrix
      (d := fun v ↦ G.dist (q (G.connectedComponentMk v)) v) hp hd
    have : Module.Finite R M := .span_of_finite R (Set.finite_range _)
    exact (LinearIndependent.of_comp M.subtype hw).fintype_card_le_finrank

/-- The incidence matrix of the complete bipartite graph `K_{m,n}` with `m, n ≥ 1` has rank
`m + n - 1`. -/
@[simp]
theorem rank_incMatrix_completeBipartiteGraph {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] (R : Type*) [Semiring R]
    [IsCancelAdd R] [StrongRankCondition R] :
    ((completeBipartiteGraph ι κ).incMatrix R).rank = Fintype.card ι + Fintype.card κ - 1 := by
  rw [(IsBipartite.completeBipartiteGraph ι κ).rank_incMatrix,
    card_connectedComponent_eq_one_iff.2 (connected_completeBipartiteGraph ι κ), Fintype.card_sum]

end Rank

end SimpleGraph

namespace Matrix

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **The matrix of row and column sums.** The matrix which sends an `ι × κ` table to its row sums
and its column sums consists of the columns of the incidence matrix of the complete bipartite graph
at the edges. -/
theorem fromRows_one_submatrix_fst_snd (R : Type*) [Zero R] [One R] :
    fromRows ((1 : Matrix ι ι R).submatrix id Prod.fst) ((1 : Matrix κ κ R).submatrix id Prod.snd) =
      ((completeBipartiteGraph ι κ).incMatrix R).submatrix id
        fun p : ι × κ ↦ s(.inl p.1, .inr p.2) := by
  ext (i | j) p <;>
    simp [Matrix.one_apply, SimpleGraph.incMatrix_apply', SimpleGraph.mk'_mem_incidenceSet_iff]

/-- The matrix of row and column sums of `m × n` tables with `m, n ≥ 1` has rank `m + n - 1`. -/
theorem rank_fromRows_one_submatrix_fst_snd [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (R : Type*) [Semiring R] [IsCancelAdd R] [StrongRankCondition R] :
    (fromRows ((1 : Matrix ι ι R).submatrix id Prod.fst)
      ((1 : Matrix κ κ R).submatrix id Prod.snd)).rank = Fintype.card ι + Fintype.card κ - 1 := by
  rw [fromRows_one_submatrix_fst_snd,
    SimpleGraph.rank_submatrix_incMatrix SimpleGraph.edgeSet_completeBipartiteGraph.subset,
    SimpleGraph.rank_incMatrix_completeBipartiteGraph]

/-- The rows of the matrix of row and column sums of `m × n` tables with `m, n ≥ 1` are linearly
independent once any one of them is left out. -/
theorem linearIndepOn_row_fromRows_one_submatrix_fst_snd [Nonempty ι] [Nonempty κ] (R : Type*)
    [Semiring R] [IsCancelAdd R] (z : ι ⊕ κ) :
    LinearIndepOn R (fromRows ((1 : Matrix ι ι R).submatrix id Prod.fst)
      ((1 : Matrix κ κ R).submatrix id Prod.snd)).row {z}ᶜ := by
  rw [fromRows_one_submatrix_fst_snd, SimpleGraph.linearIndepOn_row_submatrix_incMatrix_iff
    SimpleGraph.edgeSet_completeBipartiteGraph.subset]
  exact (SimpleGraph.connected_completeBipartiteGraph ι κ).preconnected
    |>.linearIndepOn_row_incMatrix_compl_singleton z

end Matrix
