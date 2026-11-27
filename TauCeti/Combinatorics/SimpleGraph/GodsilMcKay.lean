/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.LinearCombination

/-!
# Godsil–McKay switching

Godsil–McKay switching changes a finite simple graph `G` into a graph with the same adjacency
characteristic polynomial, and whose complement has the same characteristic polynomial as the
complement of `G`. It is the standard source of cospectral mates with cospectral complements.

The data is a *Godsil–McKay partition*: a map `cell : V → Option ι` whose cells
`X_i = cell⁻¹ (some i)` are equitable in the subgraph they induce (each vertex of `X_i` has the
same number `b_ij` of neighbours in `X_j`), and such that each vertex of `Y = cell⁻¹ none` has
none, exactly half, or all of each `X_i` as neighbours. Switching complements the adjacency
between `y ∈ Y` and `X_i` whenever `y` has exactly half of `X_i` as neighbours.

The switched adjacency matrix is conjugate to the original one by the block-diagonal matrix `Q`
with blocks `(2 / |X_i|) J - I` on the cells `X_i` and the identity on `Y`. This matrix is
symmetric, is an involution and fixes the all-ones matrix `J`. Each block of the adjacency matrix
between two cells has constant row and column sums, by equitability and double counting, so it
commutes with the blocks of `Q`. A column of the block between `X_i` and a vertex of `Y` is zero,
all ones, or has exactly half its entries equal to one, and `(2 / |X_i|) J - I` fixes the first
two and complements the third.

Cells are allowed to be empty: an empty cell has no vertices and plays no role.

## Main definitions

* `SimpleGraph.GodsilMcKayPartition G ι`: the data of a Godsil–McKay switching of `G`.
* `SimpleGraph.GodsilMcKayPartition.Flips`: the pairs `(y, x)` with `y ∈ Y` and `x ∈ X_i`
  where `y` has exactly half of `X_i` as neighbours.
* `SimpleGraph.GodsilMcKayPartition.switch`: the switched graph.
* `SimpleGraph.GodsilMcKayPartition.conjMatrix`: the conjugating matrix `Q`.
* `SimpleGraph.GodsilMcKayPartition.switchPartition`: the same cells, as a Godsil–McKay partition
  of the switched graph.

## Main results

* `SimpleGraph.GodsilMcKayPartition.switch_switchPartition`: switching twice returns `G`.
* `SimpleGraph.GodsilMcKayPartition.isSymm_conjMatrix`,
  `SimpleGraph.GodsilMcKayPartition.conjMatrix_mul_self`,
  `SimpleGraph.GodsilMcKayPartition.conjMatrix_mul_of_one` and
  `SimpleGraph.GodsilMcKayPartition.of_one_mul_conjMatrix`: `Q` is symmetric, `Q² = I` and
  `QJ = JQ = J`.
* `SimpleGraph.GodsilMcKayPartition.conjMatrix_mul_adjMatrix_mul_conjMatrix`: **`Q` conjugates
  the adjacency matrix of `G` to that of the switched graph**, and
  `SimpleGraph.GodsilMcKayPartition.conjMatrix_mul_adjMatrix_compl_mul_conjMatrix` does the same
  for the complements.
* `SimpleGraph.GodsilMcKayPartition.charpoly_adjMatrix_switch` and
  `SimpleGraph.GodsilMcKayPartition.charpoly_adjMatrix_compl_switch`: switching preserves the
  characteristic polynomial of the adjacency matrix and of the adjacency matrix of the complement,
  over every commutative ring.

The matrix identities are stated over a field `K`; `Q² = I` holds in every field, while `QJ = J`
and the conjugation identities need the cell sizes to be invertible, so they assume
characteristic zero.

## References

* C. D. Godsil and B. D. McKay, *Constructing cospectral graphs*, Aequationes Math. 25 (1982),
  257–268.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §1.8.3.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The data of a **Godsil–McKay switching** of `G`: the cell of each vertex, `some i` for the
cell `X_i` and `none` for the remaining set `Y`, such that the partition of the union of the `X_i`
is equitable in the subgraph it induces, and every vertex of `Y` has none, exactly half, or all of
each `X_i` as neighbours. -/
structure GodsilMcKayPartition (ι : Type*) [DecidableEq ι] where
  /-- The cell of a vertex: `some i` for the cell `X_i`, and `none` for `Y`. -/
  cell : V → Option ι
  /-- The partition into the cells `X_i` is equitable: two vertices of one cell have the same
  number of neighbours in each cell. -/
  equitable ⦃x x' : V⦄ ⦃i : ι⦄ (hx : cell x = some i) (hx' : cell x' = some i) (j : ι) :
    #{z ∈ G.neighborFinset x | cell z = some j} = #{z ∈ G.neighborFinset x' | cell z = some j}
  /-- Each vertex of `Y` has none, exactly half, or all of each cell `X_i` as neighbours. -/
  outside ⦃y : V⦄ (hy : cell y = none) (i : ι) :
    #{z ∈ G.neighborFinset y | cell z = some i} = 0 ∨
      2 * #{z ∈ G.neighborFinset y | cell z = some i} = #{z | cell z = some i} ∨
      #{z ∈ G.neighborFinset y | cell z = some i} = #{z | cell z = some i}

namespace GodsilMcKayPartition

variable {G} {ι : Type*} [DecidableEq ι] (P : G.GodsilMcKayPartition ι)

/-- The neighbours of `y` in the cell `X_i`, as the vertices of `X_i` adjacent to `y`. -/
private theorem filter_neighborFinset_eq (H : SimpleGraph V) [DecidableRel H.Adj] (y : V)
    (i : ι) :
    ({z ∈ H.neighborFinset y | P.cell z = some i} : Finset V) =
      ({z | P.cell z = some i} : Finset V).filter (H.Adj y) := by
  rw [neighborFinset_eq_filter, filter_filter, filter_filter]
  simp_rw [and_comm]

/-- **Double counting in an equitable partition.** If `u ∈ X_i` and `w ∈ X_j`, the number of
edges between `X_i` and `X_j` is both `|X_j|` times the number of neighbours of `w` in `X_i`, and
`|X_i|` times the number of neighbours of `u` in `X_j`. -/
theorem card_mul_card_neighborFinset_filter {u w : V} {i j : ι} (hu : P.cell u = some i)
    (hw : P.cell w = some j) :
    #{z | P.cell z = some j} * #{z ∈ G.neighborFinset w | P.cell z = some i} =
      #{z | P.cell z = some i} * #{z ∈ G.neighborFinset u | P.cell z = some j} := by
  rw [← sum_const_nat (s := ({z | P.cell z = some j} : Finset V))
      (f := fun a ↦ #{z ∈ G.neighborFinset a | P.cell z = some i})
      fun a ha ↦ P.equitable (mem_filter.mp ha).2 hw i,
    ← sum_const_nat (s := ({z | P.cell z = some i} : Finset V))
      (f := fun a ↦ #{z ∈ G.neighborFinset a | P.cell z = some j})
      fun a ha ↦ P.equitable (mem_filter.mp ha).2 hu j]
  simp_rw [P.filter_neighborFinset_eq G]
  exact (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (r := G.Adj)).trans
    (sum_congr rfl fun b _ ↦ congrArg card (filter_congr fun a _ ↦ G.adj_comm a b))

/-- The pairs whose adjacency the switching complements: `Flips y x` holds when `y ∈ Y`,
`x ∈ X_i`, and `y` has exactly half of `X_i` as neighbours. -/
def Flips (y x : V) : Prop :=
  P.cell y = none ∧ ∃ i, P.cell x = some i ∧
    2 * #{z ∈ G.neighborFinset y | P.cell z = some i} = #{z | P.cell z = some i}

instance : DecidableRel P.Flips := fun y x ↦
  inferInstanceAs (Decidable (P.cell y = none ∧ ∃ i, P.cell x = some i ∧
    2 * #{z ∈ G.neighborFinset y | P.cell z = some i} = #{z | P.cell z = some i}))

/-- For `y ∈ Y` and `x ∈ X_i`, `y` flips `x` exactly when `y` has exactly half of `X_i` as
neighbours. -/
theorem flips_iff {y x : V} {i : ι} (hy : P.cell y = none) (hx : P.cell x = some i) :
    P.Flips y x ↔
      2 * #{z ∈ G.neighborFinset y | P.cell z = some i} = #{z | P.cell z = some i} := by
  simp [Flips, hy, hx]

/-- Only vertices of `Y` flip. -/
theorem not_flips_of_ne_none {y x : V} (hy : P.cell y ≠ none) : ¬P.Flips y x :=
  fun h ↦ hy h.1

/-- No vertex of `Y` is flipped. -/
theorem not_flips_of_eq_none {y x : V} (hx : P.cell x = none) : ¬P.Flips y x := by
  simp [Flips, hx]

/-- **The Godsil–McKay switched graph**: the adjacency of `x` and `y` is complemented exactly
when one of them flips the other. -/
def switch : SimpleGraph V where
  Adj x y := Xor (G.Adj x y) (P.Flips x y ∨ P.Flips y x)
  symm := ⟨fun x y h ↦ by rwa [G.adj_comm, or_comm]⟩
  loopless := ⟨fun x h ↦ by
    have hx : ¬P.Flips x x := fun h ↦ by simp [Flips, h.1] at h
    simp [hx] at h⟩

instance : DecidableRel P.switch.Adj := fun x y ↦
  inferInstanceAs (Decidable (Xor (G.Adj x y) (P.Flips x y ∨ P.Flips y x)))

@[simp]
theorem switch_adj {x y : V} :
    P.switch.Adj x y ↔ Xor (G.Adj x y) (P.Flips x y ∨ P.Flips y x) :=
  Iff.rfl

/-- Away from flipped pairs, the switched graph agrees with `G`. -/
theorem switch_adj_of_not_flips {x y : V} (hxy : ¬P.Flips x y) (hyx : ¬P.Flips y x) :
    P.switch.Adj x y ↔ G.Adj x y := by
  simp [xor_def, hxy, hyx]

/-- Inside `Y`, the switched graph agrees with `G`. -/
theorem switch_adj_of_eq_none {x y : V} (hx : P.cell x = none) (hy : P.cell y = none) :
    P.switch.Adj x y ↔ G.Adj x y :=
  P.switch_adj_of_not_flips (P.not_flips_of_eq_none hy) (P.not_flips_of_eq_none hx)

/-- Inside the union of the cells `X_i`, the switched graph agrees with `G`. -/
theorem switch_adj_of_ne_none {x y : V} (hx : P.cell x ≠ none) (hy : P.cell y ≠ none) :
    P.switch.Adj x y ↔ G.Adj x y :=
  P.switch_adj_of_not_flips (P.not_flips_of_ne_none hx) (P.not_flips_of_ne_none hy)

/-- Between `y ∈ Y` and `x ∈ X_i`, the switched graph complements the adjacency of `G` exactly
when `y` has exactly half of `X_i` as neighbours. -/
theorem switch_adj_of_eq_none_of_eq_some {y x : V} {i : ι} (hy : P.cell y = none)
    (hx : P.cell x = some i) :
    P.switch.Adj y x ↔
      Xor (G.Adj y x) (2 * #{z ∈ G.neighborFinset y | P.cell z = some i} =
        #{z | P.cell z = some i}) := by
  rw [switch_adj, ← P.flips_iff hy hx, or_iff_left (P.not_flips_of_ne_none (by simp [hx]))]

/-- **Switching keeps the number of neighbours in each cell.** -/
theorem card_switch_neighborFinset_filter (y : V) (i : ι) :
    #{z ∈ P.switch.neighborFinset y | P.cell z = some i} =
      #{z ∈ G.neighborFinset y | P.cell z = some i} := by
  rw [P.filter_neighborFinset_eq, P.filter_neighborFinset_eq]
  by_cases hy : P.cell y = none
  · by_cases hhalf :
        2 * #{z ∈ G.neighborFinset y | P.cell z = some i} = #{z | P.cell z = some i}
    · -- `y` sees exactly half of `X_i`, and the switch exchanges the two halves
      classical
      have hflip : ({z | P.cell z = some i} : Finset V).filter (P.switch.Adj y) =
          ({z | P.cell z = some i} : Finset V).filter (fun z ↦ ¬G.Adj y z) :=
        filter_congr fun z hz ↦ by
          rw [P.switch_adj_of_eq_none_of_eq_some hy (mem_filter.mp hz).2]
          simp [xor_def, hhalf]
      rw [hflip, filter_not, card_sdiff_of_subset (filter_subset _ _),
        ← P.filter_neighborFinset_eq G]
      omega
    · refine congrArg card (filter_congr fun z hz ↦ ?_)
      rw [P.switch_adj_of_eq_none_of_eq_some hy (mem_filter.mp hz).2]
      simp [xor_def, hhalf]
  · refine congrArg card (filter_congr fun z hz ↦ P.switch_adj_of_ne_none hy ?_)
    simp [(mem_filter.mp hz).2]

/-- The cells of a Godsil–McKay partition of `G` form a Godsil–McKay partition of the switched
graph. -/
def switchPartition : P.switch.GodsilMcKayPartition ι where
  cell := P.cell
  equitable x x' i hx hx' j := by
    rw [P.card_switch_neighborFinset_filter, P.card_switch_neighborFinset_filter]
    exact P.equitable hx hx' j
  outside y hy i := by
    rw [P.card_switch_neighborFinset_filter]
    exact P.outside hy i

/-- The switched partition has the same cells. -/
@[simp]
theorem switchPartition_cell : P.switchPartition.cell = P.cell :=
  (rfl)

/-- The switched partition flips the same pairs. -/
@[simp]
theorem flips_switchPartition : P.switchPartition.Flips = P.Flips := by
  ext y x
  simp only [Flips, switchPartition_cell, P.card_switch_neighborFinset_filter]

/-- **Switching twice returns the original graph.** -/
@[simp]
theorem switch_switchPartition : P.switchPartition.switch = G := by
  ext x y
  simp only [switch_adj, flips_switchPartition]
  by_cases h : P.Flips x y ∨ P.Flips y x <;> simp [xor_def, h]

/-! ### The conjugating matrix -/

variable [DecidableEq V] (K : Type*) [Field K]

/-- The **conjugating matrix** of a Godsil–McKay switching: the block-diagonal matrix with block
`(2 / |X_i|) J - I` on each cell `X_i`, the identity on `Y`, and `0` elsewhere. -/
def conjMatrix : Matrix V V K :=
  of fun x y ↦
    match P.cell x with
    | none => if x = y then 1 else 0
    | some i =>
        (if P.cell y = some i then 2 / (#{z | P.cell z = some i} : K) else 0) -
          if x = y then 1 else 0

variable {K}

/-- The rows of `Q` at vertices of `Y` are those of the identity. -/
theorem conjMatrix_apply_of_eq_none {x : V} (hx : P.cell x = none) (y : V) :
    P.conjMatrix K x y = (1 : Matrix V V K) x y := by
  simp [conjMatrix, hx, Matrix.one_apply]

/-- The row of `Q` at a vertex of `X_i` is that of `(2 / |X_i|) J - I` on `X_i`, and zero off
`X_i`. -/
theorem conjMatrix_apply_of_eq_some {x : V} {i : ι} (hx : P.cell x = some i) (y : V) :
    P.conjMatrix K x y =
      (if P.cell y = some i then 2 / (#{z | P.cell z = some i} : K) else 0) -
        (1 : Matrix V V K) x y := by
  simp [conjMatrix, hx, Matrix.one_apply]

/-- `Q` is symmetric, as a transpose identity. -/
@[simp]
theorem transpose_conjMatrix : (P.conjMatrix K)ᵀ = P.conjMatrix K := by
  ext x y
  rw [transpose_apply]
  rcases hx : P.cell x with _ | i <;> rcases hy : P.cell y with _ | j
  · simp [P.conjMatrix_apply_of_eq_none hx, P.conjMatrix_apply_of_eq_none hy, Matrix.one_apply,
      eq_comm]
  · have hxy : x ≠ y := by rintro rfl; simp_all
    rw [P.conjMatrix_apply_of_eq_some hy, P.conjMatrix_apply_of_eq_none hx]
    simp [hx, hxy, hxy.symm]
  · have hxy : x ≠ y := by rintro rfl; simp_all
    rw [P.conjMatrix_apply_of_eq_none hy, P.conjMatrix_apply_of_eq_some hx]
    simp [hy, hxy, hxy.symm]
  · rw [P.conjMatrix_apply_of_eq_some hx, P.conjMatrix_apply_of_eq_some hy]
    by_cases hij : i = j
    · subst hij
      simp [Matrix.one_apply, hx, hy, eq_comm]
    · have hxy : x ≠ y := by rintro rfl; simp_all
      simp [hx, hy, hij, Ne.symm hij, hxy, hxy.symm]

/-- **`Q` is symmetric.** -/
@[simp]
theorem isSymm_conjMatrix : (P.conjMatrix K).IsSymm :=
  P.transpose_conjMatrix

/-- Multiplying by `Q` on the left leaves the rows of `Y` alone. -/
theorem conjMatrix_mul_apply_of_eq_none (M : Matrix V V K) {u : V} (hu : P.cell u = none)
    (w : V) : (P.conjMatrix K * M) u w = M u w := by
  simp [Matrix.mul_apply, P.conjMatrix_apply_of_eq_none hu, Matrix.one_apply]

/-- Multiplying by `Q` on the left replaces a row of `X_i` by `2 / |X_i|` times the sum of the
rows of `X_i`, minus itself. -/
theorem conjMatrix_mul_apply_of_eq_some (M : Matrix V V K) {u : V} {i : ι}
    (hu : P.cell u = some i) (w : V) :
    (P.conjMatrix K * M) u w =
      2 / (#{z | P.cell z = some i} : K) * ∑ z with P.cell z = some i, M z w - M u w := by
  rw [Matrix.mul_apply]
  simp_rw [P.conjMatrix_apply_of_eq_some hu, sub_mul, sum_sub_distrib, ite_mul, zero_mul,
    ← sum_filter, ← mul_sum, Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq,
    mem_univ, ite_true]

/-- Multiplying by `Q` on the right leaves the columns of `Y` alone. -/
theorem mul_conjMatrix_apply_of_eq_none (M : Matrix V V K) (u : V) {w : V}
    (hw : P.cell w = none) : (M * P.conjMatrix K) u w = M u w := by
  rw [← transpose_transpose (M * _), transpose_apply, transpose_mul, transpose_conjMatrix,
    P.conjMatrix_mul_apply_of_eq_none _ hw, transpose_apply]

/-- Multiplying by `Q` on the right replaces a column of `X_j` by `2 / |X_j|` times the sum of the
columns of `X_j`, minus itself. -/
theorem mul_conjMatrix_apply_of_eq_some (M : Matrix V V K) (u : V) {w : V} {j : ι}
    (hw : P.cell w = some j) :
    (M * P.conjMatrix K) u w =
      2 / (#{z | P.cell z = some j} : K) * ∑ z with P.cell z = some j, M u z - M u w := by
  rw [← transpose_transpose (M * _), transpose_apply, transpose_mul, transpose_conjMatrix,
    P.conjMatrix_mul_apply_of_eq_some _ hw]
  simp

/-- The sum of the entries of `Q` in a column over a cell `X_i`. -/
private theorem sum_conjMatrix_apply (i : ι) (w : V) :
    ∑ z with P.cell z = some i, P.conjMatrix K z w =
      if P.cell w = some i then (#{z | P.cell z = some i} : K) *
        (2 / #{z | P.cell z = some i}) - 1 else 0 := by
  rw [sum_congr rfl fun z hz ↦ P.conjMatrix_apply_of_eq_some (mem_filter.mp hz).2 w,
    sum_sub_distrib, sum_const, nsmul_eq_mul]
  simp only [Matrix.one_apply, sum_ite_eq', mem_filter, mem_univ, true_and]
  split_ifs <;> simp

/-- **`Q` is an involution.** -/
theorem conjMatrix_mul_self : P.conjMatrix K * P.conjMatrix K = 1 := by
  ext u w
  rcases hu : P.cell u with _ | i
  · rw [P.conjMatrix_mul_apply_of_eq_none _ hu, P.conjMatrix_apply_of_eq_none hu]
  · rw [P.conjMatrix_mul_apply_of_eq_some _ hu, P.sum_conjMatrix_apply,
      P.conjMatrix_apply_of_eq_some hu]
    split_ifs
    · -- a cell whose size vanishes in `K` carries the block `-I`
      by_cases hm : (#{z | P.cell z = some i} : K) = 0
      · simp [hm]
      · field_simp
        ring
    · ring

variable [CharZero K]

omit [DecidableEq V] in
/-- A cell containing a vertex has a nonzero number of elements in a field of characteristic
zero. -/
private theorem card_cell_ne_zero {x : V} {i : ι} (hx : P.cell x = some i) :
    (#{z | P.cell z = some i} : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨x, by simp [hx]⟩)

/-- **`Q` fixes the all-ones matrix**, on the left. -/
theorem conjMatrix_mul_of_one : P.conjMatrix K * of 1 = of 1 := by
  ext u w
  rcases hu : P.cell u with _ | i
  · rw [P.conjMatrix_mul_apply_of_eq_none _ hu]
  · rw [P.conjMatrix_mul_apply_of_eq_some _ hu]
    simp only [of_apply, Pi.one_apply, sum_const, nsmul_eq_mul, mul_one]
    field_simp [P.card_cell_ne_zero (K := K) hu]
    ring

/-- **`Q` fixes the all-ones matrix**, on the right. -/
theorem of_one_mul_conjMatrix : of 1 * P.conjMatrix K = of 1 := by
  have hJ : (of 1 : Matrix V V K)ᵀ = of 1 := by
    ext
    simp
  rw [← transpose_transpose (of 1 * _), transpose_mul, transpose_conjMatrix, hJ,
    conjMatrix_mul_of_one, hJ]

omit [DecidableEq V] [CharZero K] in
/-- The sum of a row of an adjacency matrix over a cell is the number of neighbours in it. -/
private theorem sum_adjMatrix_apply (H : SimpleGraph V) [DecidableRel H.Adj] (y : V) (i : ι) :
    ∑ z with P.cell z = some i, H.adjMatrix K y z =
      (#{z ∈ H.neighborFinset y | P.cell z = some i} : K) := by
  rw [neighborFinset_eq_filter, filter_filter]
  simp [sum_boole, filter_filter, and_comm]

omit [DecidableEq V] in
/-- The entry of the switched adjacency matrix between `y ∈ Y` and `x ∈ X_i`, in the form in which
it enters the conjugation by `Q`. -/
private theorem adjMatrix_switch_apply_of_eq_none_of_eq_some {y x : V} {i : ι}
    (hy : P.cell y = none) (hx : P.cell x = some i) :
    P.switch.adjMatrix K y x =
      2 / (#{z | P.cell z = some i} : K) * #{z ∈ G.neighborFinset y | P.cell z = some i} -
        G.adjMatrix K y x := by
  have hm := P.card_cell_ne_zero (K := K) hx
  have hpos : 0 < #{z | P.cell z = some i} := card_pos.mpr ⟨x, by simp [hx]⟩
  have hsub : ({z ∈ G.neighborFinset y | P.cell z = some i} : Finset V) ⊆
      ({z | P.cell z = some i} : Finset V) := by
    simp [subset_iff]
  simp only [adjMatrix_apply, P.switch_adj_of_eq_none_of_eq_some hy hx]
  rcases P.outside hy i with h0 | hhalf | hfull
  · -- `y` has no neighbour in `X_i`
    have hadj : ¬G.Adj y x := fun hadj ↦ by
      rw [card_eq_zero, filter_eq_empty_iff] at h0
      exact h0 ((mem_neighborFinset _ _ _).mpr hadj) hx
    simp [hadj, h0, show (0 : ℕ) ≠ #{z | P.cell z = some i} by omega]
  · -- `y` has exactly half of `X_i` as neighbours, and the adjacency is complemented
    have h2 : (2 : K) / #{z | P.cell z = some i} * #{z ∈ G.neighborFinset y | P.cell z = some i}
        = 1 := by
      rw [← hhalf]
      push_cast
      field_simp [show (#{z ∈ G.neighborFinset y | P.cell z = some i} : K) ≠ 0 by
        rw [← hhalf] at hm; push_cast at hm; exact right_ne_zero_of_mul hm]
    rw [h2]
    by_cases hadj : G.Adj y x <;> simp [hadj, hhalf]
  · -- `y` has all of `X_i` as neighbours
    have hadj : G.Adj y x := by
      have heq := eq_of_subset_of_card_le hsub hfull.ge
      have hmem : x ∈ ({z | P.cell z = some i} : Finset V) := by simp [hx]
      rw [← heq, mem_filter, mem_neighborFinset] at hmem
      exact hmem.1
    rw [hfull]
    simp [hadj, show 2 * #{z | P.cell z = some i} ≠ #{z | P.cell z = some i} by omega,
      div_mul_cancel₀ _ hm]
    norm_num

/-- **`Q` intertwines the adjacency matrices of `G` and of the switched graph.** -/
theorem conjMatrix_mul_adjMatrix :
    P.conjMatrix K * G.adjMatrix K = P.switch.adjMatrix K * P.conjMatrix K := by
  ext u w
  rcases hu : P.cell u with _ | i <;> rcases hw : P.cell w with _ | j
  · rw [P.conjMatrix_mul_apply_of_eq_none _ hu, P.mul_conjMatrix_apply_of_eq_none _ _ hw]
    simp only [adjMatrix_apply, P.switch_adj_of_eq_none hu hw]
  · rw [P.conjMatrix_mul_apply_of_eq_none _ hu, P.mul_conjMatrix_apply_of_eq_some _ _ hw,
      P.sum_adjMatrix_apply, P.card_switch_neighborFinset_filter,
      P.adjMatrix_switch_apply_of_eq_none_of_eq_some hu hw]
    ring
  · rw [P.conjMatrix_mul_apply_of_eq_some _ hu, P.mul_conjMatrix_apply_of_eq_none _ _ hw]
    -- the adjacency matrices are symmetric, so the column of `w` is its row
    simp_rw [← transpose_apply (G.adjMatrix K), transpose_adjMatrix]
    rw [← transpose_apply (P.switch.adjMatrix K), transpose_adjMatrix, P.sum_adjMatrix_apply,
      P.adjMatrix_switch_apply_of_eq_none_of_eq_some hw hu]
  · rw [P.conjMatrix_mul_apply_of_eq_some _ hu, P.mul_conjMatrix_apply_of_eq_some _ _ hw]
    -- the adjacency matrix is symmetric, so the column of `w` is its row
    simp_rw [← transpose_apply (G.adjMatrix K), transpose_adjMatrix]
    rw [P.sum_adjMatrix_apply, P.sum_adjMatrix_apply, P.card_switch_neighborFinset_filter]
    simp only [adjMatrix_apply,
      P.switch_adj_of_ne_none (x := u) (y := w) (by simp [hu]) (by simp [hw]), G.adj_comm w u]
    congr 1
    -- the two cells have proportional neighbour counts, by double counting
    have hcount := congrArg (Nat.cast (R := K)) (P.card_mul_card_neighborFinset_filter hu hw)
    push_cast at hcount
    have hi := P.card_cell_ne_zero (K := K) hu
    have hj := P.card_cell_ne_zero (K := K) hw
    field_simp
    linear_combination hcount

/-- **The conjugating matrix conjugates the adjacency matrix of `G` to that of the switched
graph.** -/
theorem conjMatrix_mul_adjMatrix_mul_conjMatrix :
    P.conjMatrix K * G.adjMatrix K * P.conjMatrix K = P.switch.adjMatrix K := by
  rw [conjMatrix_mul_adjMatrix, Matrix.mul_assoc, conjMatrix_mul_self, Matrix.mul_one]

/-- **The conjugating matrix conjugates the adjacency matrix of the complement of `G` to that of
the complement of the switched graph.** -/
theorem conjMatrix_mul_adjMatrix_compl_mul_conjMatrix :
    P.conjMatrix K * Gᶜ.adjMatrix K * P.conjMatrix K = P.switchᶜ.adjMatrix K := by
  -- the adjacency matrix of a complement is `J - I - A`
  have hcompl (H : SimpleGraph V) [DecidableRel H.Adj] :
      Hᶜ.adjMatrix K = of 1 - 1 - H.adjMatrix K := by
    classical
    rw [← one_add_adjMatrix_add_compl_adjMatrix_eq_of_one (G := H) (α := K),
      compl_adjMatrix_eq_adjMatrix_compl]
    abel
  rw [hcompl, hcompl, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.sub_mul, conjMatrix_mul_of_one, of_one_mul_conjMatrix, Matrix.mul_one,
    conjMatrix_mul_self, conjMatrix_mul_adjMatrix_mul_conjMatrix]

omit [CharZero K] in
/-- **Godsil–McKay switching preserves the characteristic polynomial of the adjacency matrix**,
over every commutative ring. -/
theorem charpoly_adjMatrix_switch (R : Type*) [CommRing R] :
    (P.switch.adjMatrix R).charpoly = (G.adjMatrix R).charpoly := by
  refine charpoly_adjMatrix_eq_of_rat R ?_
  rw [← P.conjMatrix_mul_adjMatrix_mul_conjMatrix (K := ℚ), charpoly_mul_comm,
    ← Matrix.mul_assoc, conjMatrix_mul_self, Matrix.one_mul]

omit [CharZero K] in
/-- **Godsil–McKay switching preserves the characteristic polynomial of the adjacency matrix of the
complement**, over every commutative ring. -/
theorem charpoly_adjMatrix_compl_switch (R : Type*) [CommRing R] :
    (P.switchᶜ.adjMatrix R).charpoly = (Gᶜ.adjMatrix R).charpoly := by
  refine charpoly_adjMatrix_eq_of_rat R ?_
  rw [← P.conjMatrix_mul_adjMatrix_compl_mul_conjMatrix (K := ℚ), charpoly_mul_comm,
    ← Matrix.mul_assoc, conjMatrix_mul_self, Matrix.one_mul]

end GodsilMcKayPartition

end SimpleGraph
