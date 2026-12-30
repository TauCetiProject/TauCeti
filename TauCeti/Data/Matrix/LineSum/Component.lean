/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Data.Matrix.Marginals
public import TauCeti.Data.Matrix.SupportGraph
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Data.Finset.Preimage
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Components of a matrix with constant line sums

Let `A` be a matrix all of whose row and column sums are equal to `r`. A *component* of `A` is a
pair `(S, T)` of a nonempty set of rows and a set of columns of the same size such that the
submatrix of `A` on `S × T` again has all row and column sums equal to `r`. The *irreducible*
components are the minimal ones.

If the entries lie in `ℕ`, or in any canonically ordered cancellative additive monoid such as
`ℝ≥0`, and `r ≠ 0`, then, for nonempty `S`, the pair `(S, T)` is a component exactly when `A` is a
direct sum of its submatrices on `S × T` and on `Sᶜ × Tᶜ`, up to the order of the rows and columns.
The irreducible components are then the connected components of the bipartite graph
`Matrix.supportGraph` of the nonzero entries of `A`. In particular every row and every column lies
in exactly one of them, so they decompose `A` into matrices with the same line sums that cannot be
decomposed further. For `r = 0` this fails: every `({i}, {j})` is an irreducible component of a zero
matrix.

The rows and columns may be indexed by different types. That the line sums of `A` are all equal to
`r` is written `A.HasMarginals (fun _ => r) (fun _ => r)`. Irreducibility in the sense of this file
is not `Matrix.IsIrreducible`, which is about strong connectivity of the directed graph of a square
matrix.

## Main definitions

* `Matrix.IsLineSumComponent A r S T`: `(S, T)` is a component of `A` for the line sum `r`.
* `Matrix.IsIrreducibleLineSumComponent A r S T`: it is a minimal component.

## Main results

* `Matrix.isLineSumComponent_iff_forall_eq_zero`: for nonempty `S`, the pair `(S, T)` is a
  component exactly when `A` vanishes on `S × Tᶜ` and on `Sᶜ × T`.
* `Matrix.IsLineSumComponent.union`, `Matrix.IsLineSumComponent.inter`,
  `Matrix.IsLineSumComponent.compl`: unions, intersections and complements of components are
  components, as soon as they contain a row.
* `Matrix.IsIrreducibleLineSumComponent.eq_of_not_disjoint`: irreducible components that meet are
  equal.
* `Matrix.IsLineSumComponent.supp_subset`: a component contains each connected component of the
  support graph that it meets.
* `Matrix.isIrreducibleLineSumComponent_iff_exists_supp_eq`: the irreducible components are the
  connected components of the support graph.
* `Matrix.HasMarginals.existsUnique_isIrreducibleLineSumComponent_mem_left` and
  `Matrix.HasMarginals.existsUnique_isIrreducibleLineSumComponent_mem_right`: every row and every
  column lies in exactly one irreducible component.
* `Matrix.isIrreducibleLineSumComponent_iff_submatrix`: `(S, T)` is an irreducible component of `A`
  exactly when the submatrix of `A` on `S × T`, with any labels, is irreducible.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd edition, §5.5, the discussion
  preceding Proposition 5.5.8.
* The definitions, the statements on one-element components, vanishing, components that meet,
  intersections, complements, irreducible components and submatrices, and some of the proofs are
  adapted from `EnumerativeCombinatorics/Definitions.lean`,
  `EnumerativeCombinatorics/ExponentialFormula/LineSumComponent.lean` and
  `EnumerativeCombinatorics/ExponentialFormula/LineSumIrreducible.lean` of
  <https://github.com/AxiomMath/EnumerativeCombinatorics> (Colin Defant, Apache-2.0, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`).
-/

public section

open Finset

namespace Matrix

variable {ι κ ι' κ' M : Type*}

section Defs

variable [AddCommMonoid M]

/-- `(S, T)` is a **component** of the matrix `A` for the line sum `r`: the set `S` of rows is
nonempty, the set `T` of columns has the same size, and all row and column sums of the submatrix of
`A` on `S × T` are equal to `r`. -/
@[mk_iff]
structure IsLineSumComponent (A : Matrix ι κ M) (r : M) (S : Finset ι) (T : Finset κ) : Prop where
  /-- A component contains a row. -/
  nonempty_left : S.Nonempty
  /-- A component has as many rows as columns. -/
  card_eq : #S = #T
  /-- The rows of the submatrix on `S × T` have sum `r`. -/
  sum_row : ∀ i ∈ S, ∑ j ∈ T, A i j = r
  /-- The columns of the submatrix on `S × T` have sum `r`. -/
  sum_col : ∀ j ∈ T, ∑ i ∈ S, A i j = r

/-- `(S, T)` is an **irreducible component** of the matrix `A` for the line sum `r`: a component
that contains no other component. The matrix `A` itself is irreducible when `(univ, univ)` is an
irreducible component. -/
def IsIrreducibleLineSumComponent (A : Matrix ι κ M) (r : M) (S : Finset ι) (T : Finset κ) : Prop :=
  Minimal (fun p : Finset ι × Finset κ => A.IsLineSumComponent r p.1 p.2) (S, T)

variable {A : Matrix ι κ M} {r : M} {S S' : Finset ι} {T T' : Finset κ}

/-- Irreducible components are the minimal elements among the components, for the inclusion of both
the sets of rows and the sets of columns. -/
theorem isIrreducibleLineSumComponent_iff_minimal :
    A.IsIrreducibleLineSumComponent r S T ↔
      Minimal (fun p : Finset ι × Finset κ => A.IsLineSumComponent r p.1 p.2) (S, T) :=
  Iff.rfl

/-- `(S, T)` is an irreducible component exactly when it is a component and every component inside
it is equal to it. -/
theorem isIrreducibleLineSumComponent_iff :
    A.IsIrreducibleLineSumComponent r S T ↔ A.IsLineSumComponent r S T ∧
      ∀ S' T', A.IsLineSumComponent r S' T' → S' ⊆ S → T' ⊆ T → S' = S ∧ T' = T := by
  simp [isIrreducibleLineSumComponent_iff_minimal, minimal_iff, Prod.forall, eq_comm]

/-- An irreducible component is a component. -/
theorem IsIrreducibleLineSumComponent.isLineSumComponent
    (h : A.IsIrreducibleLineSumComponent r S T) : A.IsLineSumComponent r S T :=
  (isIrreducibleLineSumComponent_iff_minimal.1 h).prop

/-- A component contains a column. -/
theorem IsLineSumComponent.nonempty_right (h : A.IsLineSumComponent r S T) : T.Nonempty :=
  card_pos.1 (h.card_eq ▸ card_pos.2 h.nonempty_left)

/-- Transposing a matrix exchanges the rows and the columns of its components. -/
@[simp]
theorem isLineSumComponent_transpose : Aᵀ.IsLineSumComponent r T S ↔ A.IsLineSumComponent r S T :=
  ⟨fun h => ⟨h.nonempty_right, h.card_eq.symm, by simpa using h.sum_col, by simpa using h.sum_row⟩,
    fun h => ⟨h.nonempty_right, h.card_eq.symm, by simpa using h.sum_col, by simpa using h.sum_row⟩⟩

/-- Transposing a matrix exchanges the rows and the columns of its irreducible components. -/
@[simp]
theorem isIrreducibleLineSumComponent_transpose :
    Aᵀ.IsIrreducibleLineSumComponent r T S ↔ A.IsIrreducibleLineSumComponent r S T := by
  simp only [isIrreducibleLineSumComponent_iff, isLineSumComponent_transpose]
  grind

/-- One row and one column form a component exactly when their entry is the line sum. -/
@[simp]
theorem isLineSumComponent_singleton_iff {i : ι} {j : κ} :
    A.IsLineSumComponent r {i} {j} ↔ A i j = r :=
  ⟨fun h => by simpa using h.sum_row i, fun h => ⟨by simp, by simp, by simpa, by simpa⟩⟩

/-- One row and one column form an irreducible component exactly when their entry is the line
sum. -/
@[simp]
theorem isIrreducibleLineSumComponent_singleton_iff {i : ι} {j : κ} :
    A.IsIrreducibleLineSumComponent r {i} {j} ↔ A i j = r := by
  rw [isIrreducibleLineSumComponent_iff, isLineSumComponent_singleton_iff, and_iff_left_iff_imp]
  exact fun _ S T h hS hT =>
    ⟨h.nonempty_left.subset_singleton_iff.1 hS, h.nonempty_right.subset_singleton_iff.1 hT⟩

/-- The components of a submatrix are the components of the matrix whose rows and columns are among
those of the submatrix. -/
@[simp]
theorem isLineSumComponent_submatrix (e : ι' ↪ ι) (f : κ' ↪ κ) {S : Finset ι'} {T : Finset κ'} :
    (A.submatrix e f).IsLineSumComponent r S T ↔ A.IsLineSumComponent r (S.map e) (T.map f) := by
  constructor <;> rintro ⟨hS, hcard, hrow, hcol⟩ <;> constructor <;> simp_all

/-- The irreducible components of a submatrix are the irreducible components of the matrix whose
rows and columns are among those of the submatrix. -/
@[simp]
theorem isIrreducibleLineSumComponent_submatrix (e : ι' ↪ ι) (f : κ' ↪ κ) {S : Finset ι'}
    {T : Finset κ'} : (A.submatrix e f).IsIrreducibleLineSumComponent r S T ↔
      A.IsIrreducibleLineSumComponent r (S.map e) (T.map f) := by
  simp only [isIrreducibleLineSumComponent_iff, isLineSumComponent_submatrix, subset_map_iff]
  refine and_congr_right fun _ => ⟨?_, fun h S' T' h' hS hT => ?_⟩
  · rintro h _ _ h' ⟨S', hS, rfl⟩ ⟨T', hT, rfl⟩
    simpa using h S' T' h' hS hT
  · simpa using h _ _ h' ⟨S', hS, rfl⟩ ⟨T', hT, rfl⟩

/-- `(S, T)` is an irreducible component of `A` exactly when the submatrix of `A` on `S × T`,
with its rows and columns relabelled by any bijections, is irreducible. -/
theorem isIrreducibleLineSumComponent_iff_submatrix [Fintype ι'] [Fintype κ'] (e : ι' ≃ S)
    (f : κ' ≃ T) : A.IsIrreducibleLineSumComponent r S T ↔
      (A.submatrix (fun i => (e i : ι)) fun j => (f j : κ)).IsIrreducibleLineSumComponent r
        univ univ := by
  have he : univ.map e.asEmbedding = S := by ext; simp [e.exists_congr_left]
  have hf : univ.map f.asEmbedding = T := by ext; simp [f.exists_congr_left]
  have h := isIrreducibleLineSumComponent_submatrix (A := A) (r := r) (S := univ) (T := univ)
    e.asEmbedding f.asEmbedding
  rw [he, hf, funext e.asEmbedding_apply, funext f.asEmbedding_apply] at h
  exact h.symm

end Defs

section CanonicallyOrdered

variable [AddCommMonoid M] [PartialOrder M] [IsOrderedCancelAddMonoid M] [CanonicallyOrderedAdd M]
  {A : Matrix ι κ M} {r : M} {S S' : Finset ι} {T T' : Finset κ}

/-- For a nonzero line sum `r`, the pair `(S, T)` is a component exactly when `S` is nonempty and
all row and column sums of the submatrix on `S × T` are equal to `r`: the sizes of `S` and `T` then
agree. -/
theorem isLineSumComponent_iff_of_ne_zero (hr : r ≠ 0) :
    A.IsLineSumComponent r S T ↔ S.Nonempty ∧ (∀ i ∈ S, ∑ j ∈ T, A i j = r) ∧
      ∀ j ∈ T, ∑ i ∈ S, A i j = r := by
  refine ⟨fun h => ⟨h.nonempty_left, h.sum_row, h.sum_col⟩, fun ⟨hS, hrow, hcol⟩ =>
    ⟨hS, (nsmul_left_strictMono (pos_iff_ne_zero.2 hr)).injective ?_, hrow, hcol⟩⟩
  -- Both sides are the sum of all the entries in `S × T`.
  calc #S • r = ∑ i ∈ S, ∑ j ∈ T, A i j := (sum_eq_card_nsmul hrow).symm
    _ = ∑ j ∈ T, ∑ i ∈ S, A i j := sum_comm
    _ = #T • r := sum_eq_card_nsmul hcol

variable [Fintype ι] [Fintype κ]

/-- For a nonzero line sum `r`, the whole matrix is a component exactly when it has a row and all
its line sums are equal to `r`. -/
theorem isLineSumComponent_univ_iff (hr : r ≠ 0) :
    A.IsLineSumComponent r univ univ ↔
      Nonempty ι ∧ A.HasMarginals (fun _ => r) (fun _ => r) := by
  simp [isLineSumComponent_iff_of_ne_zero hr, univ_nonempty_iff]

/-- If all line sums of `A` are equal to `r`, a row in a component has its nonzero entries in the
columns of the component. -/
private theorem IsLineSumComponent.mem_right_of_mem_left
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) (h : A.IsLineSumComponent r S T) {i : ι}
    {j : κ} (hij : A i j ≠ 0) (hi : i ∈ S) : j ∈ T := by
  by_contra hj
  exact (sum_lt_sum_of_subset (subset_univ T) (mem_univ j) hj (pos_iff_ne_zero.2 hij)
    fun _ _ _ => zero_le).ne ((h.sum_row i hi).trans (((hasMarginals_def _ _ _).1 hA).1 i).symm)

/-- If all line sums of `A` are equal to `r`, the row and the column of a nonzero entry lie in the
same components. -/
theorem IsLineSumComponent.mem_iff_mem (h : A.IsLineSumComponent r S T)
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) {i : ι} {j : κ} (hij : A i j ≠ 0) :
    i ∈ S ↔ j ∈ T :=
  ⟨h.mem_right_of_mem_left hA hij,
    (isLineSumComponent_transpose.2 h).mem_right_of_mem_left (hasMarginals_transpose.2 hA)
      (i := j) (j := i) (by simpa using hij)⟩

/-- If all line sums of `A` are equal to `r ≠ 0`, then `(S, T)` is a component exactly when `S` is
nonempty and, for each nonzero entry, its row lies in `S` exactly when its column lies in `T`. -/
theorem isLineSumComponent_iff_forall_mem_iff_mem (hr : r ≠ 0)
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) :
    A.IsLineSumComponent r S T ↔ S.Nonempty ∧ ∀ i j, A i j ≠ 0 → (i ∈ S ↔ j ∈ T) := by
  refine ⟨fun h => ⟨h.nonempty_left, fun i j => h.mem_iff_mem hA⟩, fun ⟨hS, h⟩ =>
    (isLineSumComponent_iff_of_ne_zero hr).2 ⟨hS, fun i hi => ?_, fun j hj => ?_⟩⟩
  · rw [← ((hasMarginals_def _ _ _).1 hA).1 i]
    exact sum_subset (subset_univ T) fun j _ hj => by_contra fun h0 => hj ((h i j h0).1 hi)
  · rw [← ((hasMarginals_def _ _ _).1 hA).2 j]
    exact sum_subset (subset_univ S) fun i _ hi => by_contra fun h0 => hi ((h i j h0).2 hj)

/-- If all line sums of `A` are equal to `r ≠ 0`, then, for nonempty `S`, the pair `(S, T)` is a
component exactly when `A` vanishes on `S × Tᶜ` and on `Sᶜ × T`. -/
theorem isLineSumComponent_iff_forall_eq_zero (hr : r ≠ 0)
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) (hS : S.Nonempty) :
    A.IsLineSumComponent r S T ↔
      (∀ i ∈ S, ∀ j ∉ T, A i j = 0) ∧ ∀ i ∉ S, ∀ j ∈ T, A i j = 0 := by
  rw [isLineSumComponent_iff_forall_mem_iff_mem hr hA, and_iff_right hS]
  grind

namespace IsLineSumComponent

/-- If all line sums of `A` are equal to `r ≠ 0`, the sets of rows of two components are disjoint
exactly when their sets of columns are. -/
theorem disjoint_iff_disjoint (h : A.IsLineSumComponent r S T) (hr : r ≠ 0)
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) (h' : A.IsLineSumComponent r S' T') :
    Disjoint S S' ↔ Disjoint T T' := by
  simp only [disjoint_left]
  exact (hA.biTotal_ne_zero (fun _ => hr) fun _ => hr).rel_forall fun i j hij => by
    rw [h.mem_iff_mem hA hij, h'.mem_iff_mem hA hij]

/-- If all line sums of `A` are equal to `r ≠ 0`, the rows of one component are among those of
another exactly when its columns are. So the rows of a component determine its columns. -/
theorem subset_iff_subset (h : A.IsLineSumComponent r S T) (hr : r ≠ 0)
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) (h' : A.IsLineSumComponent r S' T') :
    S ⊆ S' ↔ T ⊆ T' := by
  simp only [subset_iff]
  exact (hA.biTotal_ne_zero (fun _ => hr) fun _ => hr).rel_forall fun i j hij => by
    rw [h.mem_iff_mem hA hij, h'.mem_iff_mem hA hij]

/-- If all line sums of `A` are equal to `r ≠ 0`, a component contains all rows exactly when it
contains all columns. -/
theorem eq_univ_iff_eq_univ (h : A.IsLineSumComponent r S T) (hr : r ≠ 0)
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) : S = univ ↔ T = univ := by
  rw [← univ_subset_iff, ← univ_subset_iff]
  exact ((isLineSumComponent_univ_iff hr).2 ⟨h.nonempty_left.to_type, hA⟩).subset_iff_subset hr hA h

section DecidableEq

variable [DecidableEq ι] [DecidableEq κ]

/-- If all line sums of `A` are equal to `r ≠ 0`, the intersection of two components that have a row
in common is a component. -/
protected theorem inter (h : A.IsLineSumComponent r S T) (hr : r ≠ 0)
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) (h' : A.IsLineSumComponent r S' T')
    (hS : (S ∩ S').Nonempty) : A.IsLineSumComponent r (S ∩ S') (T ∩ T') :=
  (isLineSumComponent_iff_forall_mem_iff_mem hr hA).2 ⟨hS, fun i j hij => by
    simp only [mem_inter, h.mem_iff_mem hA hij, h'.mem_iff_mem hA hij]⟩

/-- If all line sums of `A` are equal to `r ≠ 0`, the union of two components is a component. -/
protected theorem union (h : A.IsLineSumComponent r S T) (hr : r ≠ 0)
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) (h' : A.IsLineSumComponent r S' T') :
    A.IsLineSumComponent r (S ∪ S') (T ∪ T') :=
  (isLineSumComponent_iff_forall_mem_iff_mem hr hA).2
    ⟨h.nonempty_left.mono subset_union_left, fun i j hij => by
      simp only [mem_union, h.mem_iff_mem hA hij, h'.mem_iff_mem hA hij]⟩

/-- If all line sums of `A` are equal to `r ≠ 0`, the complement of a component that does not
contain all rows is a component. A component that contains all rows also contains all columns, by
`Matrix.IsLineSumComponent.eq_univ_iff_eq_univ`. -/
protected theorem compl (h : A.IsLineSumComponent r S T) (hr : r ≠ 0)
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) (hS : S ≠ univ) :
    A.IsLineSumComponent r Sᶜ Tᶜ :=
  (isLineSumComponent_iff_forall_mem_iff_mem hr hA).2
    ⟨ne_empty_iff_nonempty.1 (by simpa using hS), fun i j hij => by
      simp only [mem_compl, h.mem_iff_mem hA hij]⟩

end DecidableEq

end IsLineSumComponent

/-- If all line sums of `A` are equal to `r ≠ 0`, an irreducible component is contained in every
component with which it has a row in common. By `Matrix.IsLineSumComponent.disjoint_iff_disjoint` it
is equivalent to have a column in common. -/
theorem IsIrreducibleLineSumComponent.subset_of_not_disjoint
    (h : A.IsIrreducibleLineSumComponent r S T) (hr : r ≠ 0)
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) (h' : A.IsLineSumComponent r S' T')
    (hS : ¬Disjoint S S') : S ⊆ S' ∧ T ⊆ T' := by
  classical
  have hinter := h.isLineSumComponent.inter hr hA h' (not_disjoint_iff_nonempty_inter.1 hS)
  obtain ⟨h₁, h₂⟩ := (isIrreducibleLineSumComponent_iff.1 h).2 _ _ hinter inter_subset_left
    inter_subset_left
  exact ⟨inter_eq_left.1 h₁, inter_eq_left.1 h₂⟩

/-- If all line sums of `A` are equal to `r ≠ 0`, two irreducible components that have a row in
common are equal. By `Matrix.IsLineSumComponent.disjoint_iff_disjoint` it is equivalent to have a
column in common. -/
theorem IsIrreducibleLineSumComponent.eq_of_not_disjoint
    (h : A.IsIrreducibleLineSumComponent r S T) (hr : r ≠ 0)
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) (h' : A.IsIrreducibleLineSumComponent r S' T')
    (hS : ¬Disjoint S S') : S = S' ∧ T = T' := by
  obtain ⟨h₁, h₂⟩ := h.subset_of_not_disjoint hr hA h'.isLineSumComponent hS
  obtain ⟨h₁', h₂'⟩ := h'.subset_of_not_disjoint hr hA h.isLineSumComponent (fun hd => hS hd.symm)
  exact ⟨h₁.antisymm h₁', h₂.antisymm h₂'⟩

/-- If all line sums of `A` are equal to `r`, a component contains each connected component of the
support graph that it meets. -/
theorem IsLineSumComponent.supp_subset (h : A.IsLineSumComponent r S T)
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) {c : A.supportGraph.ConnectedComponent}
    {v : ι ⊕ κ} (hvc : v ∈ c.supp) (hv : v ∈ S.disjSum T) : c.supp ⊆ S.disjSum T := by
  refine fun w hw => (c.reachable_of_mem_supp hvc hw).imp_of_adj
    (p := (· ∈ S.disjSum T)) ?_ hv
  rintro (i | j) (i' | j') hab hmem
  · exact absurd hab (supportGraph_not_adj_inl_inl A i i')
  · rw [inl_mem_disjSum] at hmem
    rw [inr_mem_disjSum]
    exact (h.mem_iff_mem hA ((supportGraph_adj_inl_inr A i j').1 hab)).1 hmem
  · rw [inr_mem_disjSum] at hmem
    rw [inl_mem_disjSum]
    exact (h.mem_iff_mem hA ((supportGraph_adj_inr_inl A j i').1 hab)).2 hmem
  · exact absurd hab (supportGraph_not_adj_inr_inr A j j')

/-- If all line sums of `A` are equal to `r ≠ 0`, the rows and the columns of a connected component
of the support graph form an irreducible component. -/
private theorem isIrreducibleLineSumComponent_of_supp_eq (hr : r ≠ 0)
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) {c : A.supportGraph.ConnectedComponent}
    (hc : c.supp = S.disjSum T) : A.IsIrreducibleLineSumComponent r S T := by
  have hmem (i j) (hij : A i j ≠ 0) : i ∈ S ↔ j ∈ T := by
    simpa [hc] using c.mem_supp_congr_adj ((supportGraph_adj_inl_inr A i j).2 hij)
  have hS : S.Nonempty := by
    obtain ⟨i | j, hv⟩ := c.nonempty_supp
    · exact ⟨i, by simpa [hc] using hv⟩
    · obtain ⟨i, hij⟩ := (hA.biTotal_ne_zero (fun _ => hr) fun _ => hr).2 j
      exact ⟨i, (hmem i j hij).2 (by simpa [hc] using hv)⟩
  refine isIrreducibleLineSumComponent_iff.2
    ⟨(isLineSumComponent_iff_forall_mem_iff_mem hr hA).2 ⟨hS, hmem⟩, fun S' T' h' hS' hT' => ?_⟩
  obtain ⟨i, hi⟩ := h'.nonempty_left
  have hsub := h'.supp_subset hA (c := c) (v := .inl i) (by simpa [hc] using hS' hi)
    (inl_mem_disjSum.2 hi)
  rw [hc, coe_subset, disjSum_subset, toLeft_disjSum, toRight_disjSum] at hsub
  exact ⟨hS'.antisymm hsub.1, hT'.antisymm hsub.2⟩

/-- **The irreducible components are the connected components of the support graph**: if all line
sums of `A` are equal to `r ≠ 0`, then `(S, T)` is an irreducible component exactly when the rows in
`S` and the columns in `T` are the vertices of a connected component of the bipartite graph of the
nonzero entries. -/
theorem isIrreducibleLineSumComponent_iff_exists_supp_eq (hr : r ≠ 0)
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) :
    A.IsIrreducibleLineSumComponent r S T ↔
      ∃ c : A.supportGraph.ConnectedComponent, c.supp = S.disjSum T := by
  classical
  refine ⟨fun h => ?_, fun ⟨c, hc⟩ => isIrreducibleLineSumComponent_of_supp_eq hr hA hc⟩
  obtain ⟨i, hi⟩ := h.isLineSumComponent.nonempty_left
  let c := A.supportGraph.connectedComponentMk (.inl i)
  have hc : c.supp = c.supp.toFinset.toLeft.disjSum c.supp.toFinset.toRight := by
    rw [toLeft_disjSum_toRight, Set.coe_toFinset]
  have hsub := h.isLineSumComponent.supp_subset hA
    (SimpleGraph.ConnectedComponent.connectedComponentMk_mem (v := .inl i)) (inl_mem_disjSum.2 hi)
  obtain ⟨hS, hT⟩ := subset_disjSum.1 (Set.toFinset_subset.2 hsub)
  obtain ⟨h₁, h₂⟩ := (isIrreducibleLineSumComponent_iff.1 h).2 _ _
    (isIrreducibleLineSumComponent_of_supp_eq hr hA hc).isLineSumComponent hS hT
  exact ⟨c, by rw [hc, h₁, h₂]⟩

/-- If all line sums of `A` are equal to `r ≠ 0`, every vertex of the support graph, that is, every
row and every column, lies in exactly one irreducible component. -/
private theorem HasMarginals.existsUnique_mem_disjSum
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) (hr : r ≠ 0) (v : ι ⊕ κ) :
    ∃! p : Finset ι × Finset κ,
      A.IsIrreducibleLineSumComponent r p.1 p.2 ∧ v ∈ p.1.disjSum p.2 := by
  classical
  simp only [isIrreducibleLineSumComponent_iff_exists_supp_eq hr hA]
  let u := (A.supportGraph.connectedComponentMk v).supp.toFinset
  refine ⟨(u.toLeft, u.toRight), ⟨⟨A.supportGraph.connectedComponentMk v, ?_⟩, ?_⟩, ?_⟩
  · simp [u, toLeft_disjSum_toRight]
  · simp [u, toLeft_disjSum_toRight]
  · rintro ⟨S, T⟩ ⟨⟨c, hc⟩, hv⟩
    have hcv : A.supportGraph.connectedComponentMk v = c := by
      rwa [← c.mem_supp_iff, hc, mem_coe]
    have hu : u = S.disjSum T := by simp [u, hcv, hc]
    simp [hu]

/-- **Every row lies in exactly one irreducible component** of a matrix whose line sums are all
equal to `r ≠ 0`. -/
theorem HasMarginals.existsUnique_isIrreducibleLineSumComponent_mem_left
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) (hr : r ≠ 0) (i : ι) :
    ∃! p : Finset ι × Finset κ, A.IsIrreducibleLineSumComponent r p.1 p.2 ∧ i ∈ p.1 := by
  simpa only [inl_mem_disjSum] using hA.existsUnique_mem_disjSum hr (.inl i)

/-- **Every column lies in exactly one irreducible component** of a matrix whose line sums are all
equal to `r ≠ 0`. -/
theorem HasMarginals.existsUnique_isIrreducibleLineSumComponent_mem_right
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) (hr : r ≠ 0) (j : κ) :
    ∃! p : Finset ι × Finset κ, A.IsIrreducibleLineSumComponent r p.1 p.2 ∧ j ∈ p.2 := by
  simpa only [inr_mem_disjSum] using hA.existsUnique_mem_disjSum hr (.inr j)

end CanonicallyOrdered

end Matrix
